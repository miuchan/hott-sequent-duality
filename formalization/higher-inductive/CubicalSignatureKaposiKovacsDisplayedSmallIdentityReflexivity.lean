import CubicalSignatureKaposiKovacsDisplayedSmallIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentityReflexivity

open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedRules (Endpoints overLine displayedIdentity memberProof)
open SignatureKaposiKovacsDisplayedRelativeIdentity (proofProjection liftProof liftProof_exact liftProof_parameter)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsSyntax
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt SectionAt)
open BoundSides (CubeSub)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {Δ : Context.{u}} {over : Map Δ scope.total}
  {source point : RawTerm} (domain : CheckedCode host over source)
  (selected : LiftedMember over domain.code domain.witness host point)

noncomputable abbrev meaning := identity domain selected selected

noncomputable def nativeProof : MemberAt (meaning domain selected).code :=
  let actual := meaning domain selected
  cast (congrArg SectionAt actual.code_decodes.symm)
    ⟨Term.named (MemberIdentity.refl domain.code.name selected.member.term.name selected.member.atParameter),
      fun _ => rfl⟩

theorem native_reads :
    RawTerm.elaborate host scope (.memberRefl source point) =
      some (.core (.member (meaning domain selected).code (nativeProof domain selected))) := by
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr
    ⟨domain.code, domain.checked, Option.bind_eq_some_iff.mpr ⟨selected.member, selected.reads, rfl⟩⟩

theorem nativeProof_line :
    memberProof (meaning domain selected) (nativeProof domain selected) =
      (meaning domain selected).binder.identityReflexivity := by
  let actual := meaning domain selected
  let reflected : SectionAt actual.family :=
    ⟨Term.named (MemberIdentity.refl domain.code.name selected.member.term.name selected.member.atParameter),
      fun _ => rfl⟩
  have decoded : cast (congrArg SectionAt actual.code_decodes) (nativeProof domain selected) = reflected := by
    change cast (congrArg SectionAt actual.code_decodes) (cast (congrArg SectionAt actual.code_decodes.symm) reflected) = reflected
    exact cast_cast _ _ _
  unfold memberProof
  rw [decoded]
  apply Map.equal_of_apply_eq
  intro d point
  let original := actual.binder.identityReflexivity.apply point
  exact Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode (family := actual.ambient) original.2))

/-- Relative reflexivity uses the actual native proof of the source.
Its parameter is the original displayed context, including all
earlier displayed fields. -/
noncomputable def relativeReflexivity :
    Map Δ (relativeLine domain selected selected).displayed.total :=
  let actual := meaning domain selected
  liftProof over actual.ambient actual.line (fun _ => rfl) (Map.identityMap Δ)
    (over.thenMap actual.binder.identityReflexivity) (fun _ => rfl)

theorem relativeReflexivity_parameter :
    (relativeReflexivity domain selected).thenMap (relativeLine domain selected selected).displayed.projection =
      Map.identityMap Δ :=
  liftProof_parameter over (meaning domain selected).ambient (meaning domain selected).line (fun _ => rfl)
    (Map.identityMap Δ) (over.thenMap (meaning domain selected).binder.identityReflexivity) (fun _ => rfl)

theorem relativeReflexivity_native :
    (relativeReflexivity domain selected).thenMap
      (proofProjection over (meaning domain selected).ambient (meaning domain selected).line (fun _ => rfl)).value =
      over.thenMap (memberProof (meaning domain selected) (nativeProof domain selected)) := by
  have copied := liftProof_exact over (meaning domain selected).ambient (meaning domain selected).line (fun _ => rfl)
    (Map.identityMap Δ) (over.thenMap (meaning domain selected).binder.identityReflexivity) (fun _ => rfl)
  exact copied.trans (congrArg over.thenMap (nativeProof_line domain selected).symm)

private theorem relativeReflexivity_cube {d : Nat} (parameter : Δ.At d) :
    ((relativeReflexivity domain selected).apply parameter).2.value =
      (relativeAmbient over domain.code).family.total.restrict
        ((memberInPrefix over domain.code selected.member).apply parameter) CubeSub.weaken := by
  let path := (relativeReflexivity domain selected).apply parameter
  apply ((ambient domain.code).family.reindexLift over).ext
  · have atParameter : path.1 = parameter :=
      congrArg (fun map => map.apply parameter) (relativeReflexivity_parameter domain selected)
    exact (path.2.atLine.trans (congrArg (fun atBase => Δ.restrict atBase CubeSub.weaken) atParameter)).trans
      ((((relativeAmbient over domain.code).family.projection.natural _ _).symm.trans
        (congrArg (fun atBase => Δ.restrict atBase CubeSub.weaken)
          (memberInPrefix_parameter over domain.code selected.member parameter))).symm)
  · have original := congrArg (fun map => (map.apply parameter).2.value) (relativeReflexivity_native domain selected)
    rw [nativeProof_line] at original
    exact original.trans ((((ambient domain.code).family.reindexFamilyMap over).value.natural _ _).symm.trans
      (congrArg (fun element => (ambient domain.code).family.total.restrict element CubeSub.weaken)
        (memberInPrefix_original over domain.code selected.member parameter))).symm

/-- The displayed reflexivity is a natural section constructed from the
actual chosen displayed member by cubical weakening. -/
noncomputable def largeReflexivity :
    Map Δ (displayedIdentity (relativeLine domain selected selected) (predicate domain)
      (relativeEnds domain selected selected)).family.total := by
  let path := overLine (relativeLine domain selected selected) (predicate domain) (relativeEnds domain selected selected)
  let copied := relativeReflexivity domain selected
  let full : Map Δ path.displayed.total :=
    { apply := fun parameter =>
        ⟨copied.apply parameter, {
          value := (predicate domain).family.total.restrict (selected.lift.apply parameter) CubeSub.weaken
          atLine :=
            ((predicate domain).family.projection.natural _ _).symm.trans
              ((congrArg (fun value => (relativeAmbient over domain.code).family.total.restrict value CubeSub.weaken)
                (congrArg (fun map => map.apply parameter) selected.projects)).trans
                (relativeReflexivity_cube domain selected parameter).symm)
          endpoint := fun side => by
            have overParameter : (copied.apply parameter).1 = parameter :=
              congrArg (fun map => map.apply parameter) (relativeReflexivity_parameter domain selected)
            cases side
            · exact (restrict_weaken_close (predicate domain).family.total _ false).trans
                (congrArg selected.lift.apply overParameter).symm
            · exact (restrict_weaken_close (predicate domain).family.total _ true).trans
                (congrArg selected.lift.apply overParameter).symm }⟩
      natural := fun parameter sub =>
        Sigma.ext (copied.natural parameter sub)
          (PathLine.Member.heq_value (copied.natural parameter sub)
            ((restrict_weaken_lift (predicate domain).family.total (selected.lift.apply parameter) sub).trans
              (congrArg (fun value => (predicate domain).family.total.restrict value CubeSub.weaken)
                (selected.lift.natural parameter sub)))) }
  exact full

/-- Compact reflexivity at the same small universe, preserving the
entire originally read proof. -/
noncomputable def smallReflexivity :
    Map Δ (SmallDisplayedPaths.fibrant (predicate domain)
      (overLine (relativeLine domain selected selected) (predicate domain) (relativeEnds domain selected selected))).family.total :=
  (largeReflexivity domain selected).thenMap
    (compactIso (predicate domain) (overLine (relativeLine domain selected selected) (predicate domain)
      (relativeEnds domain selected selected))).backward.value

theorem smallReflexivity_projects :
    (smallReflexivity domain selected).thenMap (SmallDisplayedPaths.fibrant (predicate domain)
      (overLine (relativeLine domain selected selected) (predicate domain) (relativeEnds domain selected selected))).family.projection =
        relativeReflexivity domain selected := rfl

theorem encoded_reflexivity_value {d : Nat} (parameter : Δ.At d) :
    ((compactIso (predicate domain) (overLine (relativeLine domain selected selected) (predicate domain)
      (relativeEnds domain selected selected))).forward.value.apply
        ((smallReflexivity domain selected).apply parameter)).2.value =
    (predicate domain).family.total.restrict (selected.lift.apply parameter) CubeSub.weaken :=
  congrArg (fun total => total.2.value) ((compactIso (predicate domain)
    (overLine (relativeLine domain selected selected) (predicate domain) (relativeEnds domain selected selected))).forward_backward
      ((largeReflexivity domain selected).apply parameter))

theorem encoded_reflexivity_faces {d : Nat} (parameter : Δ.At d) (side : Bool) :
    (predicate domain).family.total.restrict
      (((compactIso (predicate domain) (overLine (relativeLine domain selected selected) (predicate domain)
        (relativeEnds domain selected selected))).forward.value.apply
        ((smallReflexivity domain selected).apply parameter)).2.value) (CubeSub.close side) =
      selected.lift.apply parameter :=
  (congrArg (fun total => (predicate domain).family.total.restrict total (CubeSub.close side))
    (encoded_reflexivity_value domain selected parameter)).trans (restrict_weaken_close _ _ _)

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentityReflexivity
