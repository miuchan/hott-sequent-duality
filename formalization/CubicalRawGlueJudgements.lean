import CubicalRawPathJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentGlue

open BoundSides (CubeSub)
open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPiSigma (Section)

variable {context : Presheaf.{0}}

/-- Glue formation uses the actual base and face-local families, the
forward map, and its supplied uniform fibre extension. -/
structure Formation (context : Presheaf.{0}) where
  input : DisplayedGlueInput.{0} context
  base : Derivation context input.base
  part : Derivation input.face.context input.part
  extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)

abbrev Formation.type (formed : Formation context) : Small context :=
  formed.input.normalizedGlueCode formed.extension

def Formation.tree (formed : Formation context) : Derivation context formed.type :=
  .glue formed.base formed.part formed.extension

variable (input : DisplayedGlueInput.{0} context)

def Compatible (base : Section input.base) (part : Section input.part) : Prop :=
  part.member.thenMap input.forward = input.includeFace.thenMap base.member

theorem compatible_iff (base : Section input.base) (part : Section input.part) :
    Compatible input base part ↔ ∀ {d} (site : input.face.context.At d),
      input.forward.apply (part.member.apply site) = base.member.apply site.val :=
  ⟨fun equal {_} site => congrArg (fun map : Map input.face.context input.base.family.total => map.apply site) equal,
    fun pointwise => Map.equal_of_apply_eq pointwise⟩

/-- Equality of the actual base and face-local sections can be checked
by a reflected term-code presentation. The theorem demands all sites
of the declared face, including non-vertex restrictions. -/
structure BoundaryCheck where
  test : Section input.base → Section input.part → Bool
  exact : ∀ base part, test base part = true ↔ Compatible input base part

private def rawGlueValue (base : Section input.base) (part : Section input.part)
    (fit : Compatible input base part) (site : context.At d) : input.glueData.Value site where
  base := base.member.apply site
  base_at := base.indexed site
  pieces sub active := part.member.apply ⟨context.restrict site sub, active⟩
  natural sub next active composite := by
    refine (part.member.natural ⟨context.restrict site sub, active⟩ next).trans ?_
    exact congrArg part.member.apply (Subtype.ext (context.compose site sub next))
  congruent same _ _ := congrArg part.member.apply (Subtype.ext (context.congruent site same))
  agrees sub active := ((compatible_iff input base part).mp fit ⟨context.restrict site sub, active⟩).trans
    (base.member.natural site sub).symm

private def rawGlueSection (base : Section input.base) (part : Section input.part)
    (fit : Compatible input base part) : Map context input.glueData.glued where
  apply site := ⟨site, rawGlueValue input base part fit site⟩
  natural site sub := by
    refine Sigma.ext rfl (Data.Value.heq_components rfl (base.member.natural site sub) ?_)
    intro e probe old new
    exact congrArg part.member.apply (Subtype.ext (context.compose site sub probe).symm)

/-- Native introduction stores the actual checked base section and all
restrictions of the face-local section, including before the face is full. -/
def introduce (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (base : Section input.base) (part : Section input.part) (fit : Compatible input base part) :
    Section (input.normalizedGlueCode extension) :=
  ⟨(rawGlueSection input base part fit).thenMap input.normalizedGlueDecode, fun _ => rfl⟩

def unglue {extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)}
    (member : Section (input.normalizedGlueCode extension)) : Section input.base where
  member := (member.member.thenMap input.normalizedGlueEncode).thenMap input.glueData.unglue
  indexed site := ((input.normalizedGlueEncode.apply (member.member.apply site)).2.base_at).trans
    (member.indexed site)

theorem unglue_beta (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (base : Section input.base) (part : Section input.part) (fit : Compatible input base part) :
    (unglue input (introduce input extension base part fit)).member = base.member := by
  apply Map.equal_of_apply_eq
  intro d site
  exact congrArg input.glueData.unglue.apply (input.normalizedGlueEncode_decode
    ((rawGlueSection input base part fit).apply site))

theorem intro_piece (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (base : Section input.base) (part : Section input.part) (fit : Compatible input base part)
    (site : context.At d) (sub : CubeSub d e) (active : input.face.holds
      (context.restrict (input.normalizedGlueEncode.apply
        ((introduce input extension base part fit).member.apply site)).1 sub)) :
    (input.normalizedGlueEncode.apply ((introduce input extension base part fit).member.apply site)).2.pieces sub active =
      part.member.apply ⟨context.restrict site sub, active⟩ := by
  have decoded := input.normalizedGlueEncode_decode ((rawGlueSection input base part fit).apply site)
  have pieces {before after : input.glueData.glued.At d} (equal : before = after)
      (onFirst : input.face.holds (context.restrict before.1 sub))
      (onNext : input.face.holds (context.restrict after.1 sub)) :
      before.2.pieces sub onFirst = after.2.pieces sub onNext := by
    subst after
    rfl
  exact pieces decoded active active


section GlueSubstitution

variable {old new : Presheaf.{0}} {change : Map new old}
variable {original : DisplayedGlueInput.{0} old}
variable {newBase : Small new} {newPart : Small (original.face.pull change).context}
variable (baseComparison : Comparison newBase original.base change)
variable (partComparison : Comparison newPart original.part (original.face.contextMap change))

abbrev currentInput := Comparison.glueInput original change baseComparison partComparison
private abbrev rawComparison := Comparison.glueRawComparison original change baseComparison partComparison

theorem compatible_substitute (oldBase : Section original.base) (oldPart : Section original.part)
    (newBaseTerm : Section newBase) (newPartTerm : Section newPart) (oldFit : Compatible original oldBase oldPart)
    (baseMatches : Section.Compares baseComparison oldBase newBaseTerm)
    (partMatches : Section.Compares partComparison oldPart newPartTerm) :
    Compatible (currentInput baseComparison partComparison) newBaseTerm newPartTerm := by
  apply (compatible_iff _ _ _).mpr
  intro d site
  let localSpec := currentInput baseComparison partComparison
  apply baseComparison.lift.ext
  · exact (localSpec.over (newPartTerm.member.apply site)).trans
      ((congrArg Subtype.val (newPartTerm.indexed site)).trans (newBaseTerm.indexed site.val).symm)
  · exact ((rawComparison baseComparison partComparison).forward (newPartTerm.member.apply site)).trans
      ((congrArg original.forward.apply (partMatches site)).trans
        (((compatible_iff original oldBase oldPart).mp oldFit ((original.face.contextMap change).apply site)).trans
          (baseMatches site.val).symm))

private theorem raw_introduction_substitute (oldBase : Section original.base) (oldPart : Section original.part)
    (newBaseTerm : Section newBase) (newPartTerm : Section newPart) (oldFit : Compatible original oldBase oldPart)
    (baseMatches : Section.Compares baseComparison oldBase newBaseTerm)
    (partMatches : Section.Compares partComparison oldPart newPartTerm) (site : new.At d) :
    (rawComparison baseComparison partComparison).familyMap.value.apply
      ((rawGlueSection (currentInput baseComparison partComparison) newBaseTerm newPartTerm
        (compatible_substitute baseComparison partComparison oldBase oldPart newBaseTerm newPartTerm
          oldFit baseMatches partMatches)).apply site) =
    (rawGlueSection original oldBase oldPart oldFit).apply (change.apply site) := by
  refine Sigma.ext rfl (Data.Value.heq_components rfl (baseMatches site) ?_)
  intro e sub before after
  let raw := rawComparison baseComparison partComparison
  let localSite : (original.face.pull change).context.At e := ⟨new.restrict site sub, (raw.sideActive sub).mpr after⟩
  have projectedSite : (original.face.contextMap change).apply localSite =
      (⟨old.restrict (change.apply site) sub, after⟩ : original.face.context.At e) :=
    Subtype.ext (change.natural site sub).symm
  exact (partMatches localSite).trans (congrArg oldPart.member.apply projectedSite)

/-- Checked Glue introduction commutes with arbitrary mixed
substitution, including its entire face-local section. -/
theorem introduce_substitute
    (extension : Data.FibreExtension (data := original.glueData) (cof := Cofibrations.original))
    (oldBase : Section original.base) (oldPart : Section original.part)
    (newBaseTerm : Section newBase) (newPartTerm : Section newPart) (oldFit : Compatible original oldBase oldPart)
    (baseMatches : Section.Compares baseComparison oldBase newBaseTerm)
    (partMatches : Section.Compares partComparison oldPart newPartTerm) :
    Section.Compares (Comparison.glue original change baseComparison partComparison extension)
      (introduce original extension oldBase oldPart oldFit)
      (introduce (currentInput baseComparison partComparison)
        (Comparison.glueExtension original change baseComparison partComparison extension) newBaseTerm newPartTerm
        (compatible_substitute baseComparison partComparison oldBase oldPart newBaseTerm newPartTerm
          oldFit baseMatches partMatches)) := by
  intro d site
  let localSpec := currentInput baseComparison partComparison
  let raw := rawComparison baseComparison partComparison
  let written := rawGlueSection localSpec newBaseTerm newPartTerm
    (compatible_substitute baseComparison partComparison oldBase oldPart newBaseTerm newPartTerm oldFit baseMatches partMatches)
  change original.normalizedGlueDecode.apply
    (raw.familyMap.value.apply (localSpec.normalizedGlueEncode.apply (localSpec.normalizedGlueDecode.apply (written.apply site)))) = _
  rw [localSpec.normalizedGlueEncode_decode]
  exact congrArg original.normalizedGlueDecode.apply
    (raw_introduction_substitute baseComparison partComparison oldBase oldPart newBaseTerm newPartTerm
      oldFit baseMatches partMatches site)

/-- The local base and part can always be chosen by their canonical
Cartesian lifts. No separate agreement of environment assignments is assumed. -/
theorem introduce_substitute_recovered
    (extension : Data.FibreExtension (data := original.glueData) (cof := Cofibrations.original))
    (base : Section original.base) (part : Section original.part) (fit : Compatible original base part) :
    let localBase := Section.recover baseComparison (base.along change)
    let localPart := Section.recover partComparison (part.along (original.face.contextMap change))
    Section.Compares (Comparison.glue original change baseComparison partComparison extension)
      (introduce original extension base part fit)
      (introduce (currentInput baseComparison partComparison)
        (Comparison.glueExtension original change baseComparison partComparison extension)
        localBase localPart
        (compatible_substitute baseComparison partComparison base part localBase localPart fit
          (Section.recover_compares baseComparison base) (Section.recover_compares partComparison part))) :=
  introduce_substitute baseComparison partComparison extension base part _ _ fit
    (Section.recover_compares baseComparison base) (Section.recover_compares partComparison part)

theorem unglue_substitute
    (extension : Data.FibreExtension (data := original.glueData) (cof := Cofibrations.original))
    (oldTerm : Section (original.normalizedGlueCode extension))
    (newTerm : Section ((currentInput baseComparison partComparison).normalizedGlueCode
      (Comparison.glueExtension original change baseComparison partComparison extension)))
    (termMatches : Section.Compares (Comparison.glue original change baseComparison partComparison extension)
      oldTerm newTerm) :
    Section.Compares baseComparison (unglue original oldTerm) (unglue (currentInput baseComparison partComparison) newTerm) := by
  intro d site
  let localSpec := currentInput baseComparison partComparison
  let raw := rawComparison baseComparison partComparison
  let stored := localSpec.normalizedGlueEncode.apply (newTerm.member.apply site)
  have normal : baseComparison.map.value.apply (localSpec.glueData.unglue.apply stored) =
      original.glueData.unglue.apply (raw.familyMap.value.apply stored) := rfl
  refine normal.trans ?_
  change original.glueData.unglue.apply (raw.familyMap.value.apply stored) =
    original.glueData.unglue.apply (original.normalizedGlueEncode.apply (oldTerm.member.apply (change.apply site)))
  apply congrArg original.glueData.unglue.apply
  exact (original.normalizedGlueEncode_decode (raw.familyMap.value.apply stored)).symm.trans
    (congrArg original.normalizedGlueEncode.apply (termMatches site))

end GlueSubstitution


namespace FullIdentity

variable {base : Presheaf.{0}} (type : Small base)

private abbrev allFace := Face.full base

private def erases : Map (allFace (base := base)).context base :=
  ⟨Subtype.val, fun _ _ => rfl⟩

/-- The full-face identity Glue serves as a finite executable example. -/
def specification : DisplayedGlueInput.{0} base where
  face := allFace
  base := type
  part := type.reindex erases
  forward := (type.family.reindexFamilyMap erases).value
  over _ := rfl
  test := ⟨fun _ => true, fun _ => ⟨fun _ => True.intro, fun _ => rfl⟩⟩
  presented _ := ⟨.top, Extent.ext_holds fun _ => ⟨fun _ => rfl, fun _ => True.intro⟩⟩

private def identityComparison :
    Data.GlueComparison (specification type).glueData (Data.identityFibreData type.family.projection) (Map.identityMap base) where
  face _ := Iff.rfl
  base := FamilyMap.identityFamily type.family.projection
  part := ⟨(type.family.reindexFamilyMap erases).value, fun _ => rfl⟩
  forward _ := rfl

private def identityPartLift : (identityComparison type).part.Lift where
  lift parameter value same := (type.family.reindexLift erases).lift ⟨parameter, True.intro⟩ value same
  lift_parameter _ _ _ := congrArg Subtype.val ((type.family.reindexLift erases).lift_parameter _ _ _)
  lift_value _ _ _ := (type.family.reindexLift erases).lift_value _ _ _
  ext places members := (type.family.reindexLift erases).ext (Subtype.ext places) members

def extension : Data.FibreExtension (data := (specification type).glueData) (cof := Cofibrations.original) :=
  (identityComparison type).liftExtension (FamilyMap.identityLift type.family.projection) (identityPartLift type)
    (Data.identityFibreExtension type.kan.cchmFilling)

def formation (form : Derivation base type) : Formation base :=
  ⟨specification type, form, .pull form erases, extension type⟩

def part (term : Section type) : Section (specification type).part :=
  term.pull erases

theorem compatible (term : Section type) : Compatible (specification type) term (part type term) := by
  apply (compatible_iff _ _ _).mpr
  intro d site
  exact Section.recover_value (Comparison.canonical type erases) (term.along erases) site

end FullIdentity

end NatCubical.Glue.Sections.ReflectedTelescope.DependentGlue
