import CubicalParameterDecoratedNormalization
import CubicalRawOrdinaryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope

open BoundSides (CubeSub)
open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison)

namespace DependentGlue

open DependentPiSigma (Section section_eq_of_member)

variable {context : Presheaf.{0}} {input : DisplayedGlueInput.{0} context}
variable {extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)}

private def encoded (member : Section (input.normalizedGlueCode extension)) : Map context input.glueData.glued :=
  member.member.thenMap input.normalizedGlueEncode

/-- The entire raw Glue record at the actual parameter. This includes
all pieces on active restrictions of a root outside the face. -/
def stored (member : Section (input.normalizedGlueCode extension)) (site : context.At d) :
    input.glueData.Value site :=
  cast (congrArg input.glueData.Value (member.indexed site)) ((encoded member).apply site).2

private theorem encoded_stored (member : Section (input.normalizedGlueCode extension)) (site : context.At d) :
    (encoded member).apply site = ⟨site, stored member site⟩ := by
  refine Sigma.ext (member.indexed site) ?_
  exact cast_heq (congrArg input.glueData.Value (member.indexed site)) ((encoded member).apply site).2 |>.symm

private theorem stored_natural (member : Section (input.normalizedGlueCode extension)) (site : context.At d)
    (sub : CubeSub d e) : (stored member site).restrict sub = stored member (context.restrict site sub) := by
  have equality : (⟨context.restrict site sub, (stored member site).restrict sub⟩ : input.glueData.glued.At e) =
      ⟨context.restrict site sub, stored member (context.restrict site sub)⟩ :=
    (congrArg (fun value => input.glueData.glued.restrict value sub) (encoded_stored member site)).symm.trans
      (((encoded member).natural site sub).trans (encoded_stored member (context.restrict site sub)))
  rw [Sigma.mk.injEq] at equality
  exact eq_of_heq equality.2

private theorem stored_base (member : Section (input.normalizedGlueCode extension)) (site : context.At d) :
    (stored member site).base = (unglue input member).member.apply site :=
  (congrArg input.glueData.unglue.apply (encoded_stored member site)).symm

/-- Recover the actual face-local section from a Glue section by
reading the stored piece at the identity of each face site. -/
def restrictPart (member : Section (input.normalizedGlueCode extension)) : Section input.part where
  member :=
    { apply := fun site => ((stored member site.val).openAt site.property).val
      natural := fun site sub => by
        let saved := stored member site.val
        have active := input.face.stable site.property sub
        have opened : input.face.holds (context.restrict site.val CubeSub.identity) :=
          (context.identity site.val).symm ▸ site.property
        have later : input.face.holds (context.restrict site.val (CubeSub.identity.thenDo sub)) :=
          (congrArg (context.restrict site.val) (cube_left_identity sub)).symm ▸ active
        exact (saved.natural CubeSub.identity sub opened later).trans
          ((saved.pieces_congr (cube_left_identity sub) later active).trans
            (((saved.openAt_restrict sub active).symm).trans
              (congrArg (fun value : input.glueData.Value (context.restrict site.val sub) =>
                (value.openAt active).val) (stored_natural member site.val sub)))) }
  indexed site := Subtype.ext ((stored member site.val).openAt site.property).property

theorem stored_piece (member : Section (input.normalizedGlueCode extension)) (site : context.At d)
    (sub : CubeSub d e) (active : input.face.holds (context.restrict site sub)) :
    (stored member site).pieces sub active = (restrictPart member).member.apply ⟨context.restrict site sub, active⟩ :=
  ((stored member site).openAt_restrict sub active).symm.trans
    (congrArg (fun value : input.glueData.Value (context.restrict site sub) => (value.openAt active).val)
      (stored_natural member site sub))

theorem restrictPart_compatible (member : Section (input.normalizedGlueCode extension)) :
    Compatible input (unglue input member) (restrictPart member) := by
  apply (compatible_iff _ _ _).mpr
  intro d site
  let value := stored member site.val
  have opened : input.face.holds (context.restrict site.val CubeSub.identity) :=
    (context.identity site.val).symm ▸ site.property
  exact (value.agrees CubeSub.identity opened).trans
    ((input.base.family.total.identity _).trans (stored_base member site.val))

private theorem normalized_decode_encode (value : input.normalizedGlueFamily.total.At d) :
    input.normalizedGlueDecode.apply (input.normalizedGlueEncode.apply value) = value := by
  let saved := input.normalizedGlueEncode.apply value
  have unrestrict := congrArg input.normalizedGlueDecode.apply (input.glueData.glued.identity saved).symm
  exact unrestrict.trans (input.normalizedGlueFamily.total.identity value)

theorem restrictPart_beta (base : Section input.base) (part : Section input.part) (fit : Compatible input base part) :
    restrictPart (introduce input extension base part fit) = part := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  have opened : input.face.holds (context.restrict site.val CubeSub.identity) :=
    (context.identity site.val).symm ▸ site.property
  change (input.normalizedGlueEncode.apply ((introduce input extension base part fit).member.apply site.val)).2.pieces
    CubeSub.identity opened = part.member.apply site
  exact (intro_piece input extension base part fit site.val CubeSub.identity opened).trans
    (congrArg part.member.apply (Subtype.ext (context.identity site.val)))

/-- Reintroduction using the actual unglued section and its actual
face-local section recovers the entire original Glue section. -/
theorem introduce_eta (member : Section (input.normalizedGlueCode extension)) :
    introduce input extension (unglue input member) (restrictPart member) (restrictPart_compatible member) = member := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  let whole := unglue input member
  let part := restrictPart member
  let agreed := restrictPart_compatible member
  let rebuilt := introduce input extension whole part agreed
  have record : stored rebuilt site = stored member site := by
    apply Data.Value.ext_components
    · have beta := congrArg (fun (map : Map context input.base.family.total) => map.apply site)
        (unglue_beta input extension whole part agreed)
      exact (stored_base rebuilt site).trans (beta.trans (stored_base member site).symm)
    · intro e sub active
      change (input.normalizedGlueEncode.apply (rebuilt.member.apply site)).2.pieces sub active =
        (stored member site).pieces sub active
      exact (intro_piece input extension whole part agreed site sub active).trans (stored_piece member site sub active).symm
  have encodedSame := (encoded_stored rebuilt site).trans
    ((congrArg (fun value => (⟨site, value⟩ : input.glueData.glued.At d)) record).trans (encoded_stored member site).symm)
  exact (normalized_decode_encode (rebuilt.member.apply site)).symm.trans
    ((congrArg input.normalizedGlueDecode.apply encodedSame).trans (normalized_decode_encode (member.member.apply site)))

theorem introduce_eta_mixed {new : Presheaf.{0}} {change : Map new context}
    {newBase : Small new} {newPart : Small (input.face.pull change).context}
    (baseComparison : Comparison newBase input.base change)
    (partComparison : Comparison newPart input.part (input.face.contextMap change))
    (member : Section (input.normalizedGlueCode extension)) :
    let moved := currentInput baseComparison partComparison
    let base := unglue input member
    let part := restrictPart member
    let newBaseTerm := Section.recover baseComparison (base.along change)
    let newPartTerm := Section.recover partComparison (part.along (input.face.contextMap change))
    let fit := compatible_substitute baseComparison partComparison base part newBaseTerm newPartTerm
      (restrictPart_compatible member) (Section.recover_compares baseComparison base) (Section.recover_compares partComparison part)
    Section.Compares (Comparison.glue input change baseComparison partComparison extension) member
      (introduce moved (Comparison.glueExtension input change baseComparison partComparison extension)
        newBaseTerm newPartTerm fit) := by
  dsimp only
  intro d site
  exact (introduce_substitute_recovered baseComparison partComparison extension (unglue input member) (restrictPart member)
    (restrictPart_compatible member) site).trans (congrArg
      (fun (value : Section (input.normalizedGlueCode extension)) => value.member.apply (change.apply site))
      (introduce_eta member))

end DependentGlue

namespace DependentPiSigma.ParameterDecorated

variable {context : Presheaf.{0}} {scope : Telescope context count}

/-- Implement Glue eta with a real unglue elimination and the
reconstructed face-local section in its actual face telescope. -/
def glueEta (formed : DependentGlue.Formation context) {member : Section formed.type}
    (term : ParameterDecorated scope member) : ParameterDecorated scope member :=
  DependentGlue.introduce_eta member ▸
    .glue formed (.unglue formed term) (.given formed.part (DependentGlue.restrictPart member))
      (DependentGlue.restrictPart_compatible member)

theorem glueEta_formation (formed : DependentGlue.Formation context) {member : Section formed.type}
    (term : ParameterDecorated scope member) :
    (glueEta formed term).read.formation = formed.tree := by
  have cast_formation {old next : Section formed.type}
      (original : ParameterDecorated scope old) (same : old = next) :
      (same ▸ original : ParameterDecorated scope next).read.formation = original.read.formation := by
    subst next
    rfl
  exact cast_formation _ (DependentGlue.introduce_eta member)

theorem glueEta_reading (formed : DependentGlue.Formation context) {member : Section formed.type}
    (term : ParameterDecorated scope member) (formedHere : term.read.formation = formed.tree) :
    (glueEta formed term).inferredMember = term.inferredMember :=
  congrArg (InferredMember.mk formed.type member) ((glueEta_formation formed term).trans formedHere.symm)

theorem glueEta_tree (formed : DependentGlue.Formation context) {member : Section formed.type}
    (term : ParameterDecorated scope member) :
    (glueEta formed term).ruleTree = .node .glue [.node .unglue [term.ruleTree], .node .leaf []] := by
  have cast_tree {old next : Section formed.type}
      (original : ParameterDecorated scope old) (same : old = next) :
      (same ▸ original : ParameterDecorated scope next).ruleTree = original.ruleTree := by
    subst next
    rfl
  exact cast_tree _ (DependentGlue.introduce_eta member)

theorem glueEta_pull_reading {new : Presheaf.{0}} (formed : DependentGlue.Formation context)
    {member : Section formed.type} (term : ParameterDecorated scope member) (formedHere : term.read.formation = formed.tree)
    (target : Telescope new newCount) (change : Map new context) :
    ((glueEta formed term).pull target change).inferredMember = (term.pull target change).inferredMember := by
  simp only [inferredMember, pull_formation, glueEta_formation, formedHere]

end DependentPiSigma.ParameterDecorated

end NatCubical.Glue.Sections.ReflectedTelescope
