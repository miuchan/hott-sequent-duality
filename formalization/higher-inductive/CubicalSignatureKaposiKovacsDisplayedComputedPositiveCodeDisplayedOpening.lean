import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeNativeExample
import CubicalSignatureKaposiKovacsDisplayedScopedApplications

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedSmallIdentity
  (LiftedMember relativeAmbient relativePredicate memberInPrefix memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed)
open SignatureKaposiKovacsDisplayedProofMotive (opened displayedOpening eraseOpening erase_reflexivity parameter)
open SignatureKaposiKovacsDisplayedExternal (arguments retain localArgument local_argument sourceArgument)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Source Matches identityDomain identity_site_reads tryLiftAt tryLiftAtCompatible lift run_lift_exact)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsSyntax (RawTerm)
open BasedIdentity (PointedFamily)

noncomputable section

abbrev outerErase : Map base scope.total := Map.identityMap base

def outerUnitWitness : CodeWitness (outerErase.thenMap unitCode.name) :=
  abstractWitness unitCode.name (units (Russell.decodeFibrant unitCode.name).family.total).classify

private theorem unit_code_change {P Q : Context.{0}} (change : Map P Q) :
    change.thenMap (units Q).classify = (units P).classify :=
  (StrictSmallDisplayedPaths.classify_change (units Q) change).symm.trans
    (congrArg Fibrant.classify (units_reindex change))

theorem outer_unit_predicate {Q : Context.{0}} (atPrefix : Map Q base)
    (member : Map Q (Russell.decodeFibrant unitCode.name).family.total)
    (fits : member.thenMap (Russell.decodeFibrant unitCode.name).family.projection = atPrefix) :
    outerUnitWitness.apply atPrefix (member.thenMap (Russell.decoded.reindexFamilyMap unitCode.name).value)
      (congrArg (fun map => map.thenMap unitCode.name) fits) = (units Q).classify :=
  (abstractWitness_apply unitCode.name (units (Russell.decodeFibrant unitCode.name).family.total).classify atPrefix member fits).trans
    (unit_code_change member)

private def unitSection {P Q : Context.{0}} (family : Fibrant.{1,0} Q) (isUnit : family = units Q)
    (atPrefix : Map P Q) : Map P family.family.total :=
  cast (congrArg (fun (F : Fibrant.{1,0} Q) => Map P F.family.total) isUnit.symm)
    (atPrefix.thenMap (singleton Q).term.name)

private theorem unit_section_projects {P Q : Context.{0}} (family : Fibrant.{1,0} Q) (isUnit : family = units Q)
    (atPrefix : Map P Q) : (unitSection family isUnit atPrefix).thenMap family.family.projection = atPrefix := by
  subst family
  rfl

private theorem unit_ext {Q : Context.{0}} (family : Fibrant.{1,0} Q) (isUnit : family = units Q)
    {d : Nat} (left right : family.family.total.At d)
    (fits : family.family.projection.apply left = family.family.projection.apply right) : left = right := by
  subst family
  exact Sigma.ext fits (heq_of_eq (Unit.ext _ _))

def outerDomain : CheckedCode host outerErase (.variable 1) :=
  ⟨unitCode, outer_code_reads, outerUnitWitness⟩

private theorem relative_ambient_unit : relativeAmbient outerErase unitCode = units base :=
  (congrArg (fun F => F.reindex outerErase) (Russell.decodeFibrant_classify (units base))).trans
    (units_reindex outerErase)

private theorem relative_predicate_unit :
    relativePredicate outerErase unitCode outerUnitWitness = units (relativeAmbient outerErase unitCode).family.total := by
  have computed := outer_unit_predicate (relativeAmbient outerErase unitCode).family.projection
    ((Russell.decodeFibrant unitCode.name).family.reindexFamilyMap outerErase).value rfl
  exact (congrArg Russell.decodeFibrant computed).trans (Russell.decodeFibrant_classify _)

def outerPoint : LiftedMember outerErase outerDomain.code outerDomain.witness host (.variable 2) :=
  ⟨unitMember, outer_point_reads,
    unitSection _ relative_predicate_unit (memberInPrefix outerErase unitCode unitMember),
    unit_section_projects _ relative_predicate_unit _⟩

private abbrev pointCoreDomain := Reading.coreDomain (erase := outerErase) unitCode outerUnitWitness unitMember

private theorem point_core_flat : Russell.decodeFibrant pointCoreDomain.codeAt = units base :=
  (congrArg Russell.decodeFibrant
    (outer_unit_predicate pointCoreDomain.parameters pointCoreDomain.ordinary pointCoreDomain.fits)).trans
    (Russell.decodeFibrant_classify _)

/-- The outer lexical point is a checked unit member with a unit
    displayed witness above its actual value. -/
def outerPointReading : Reading host outerErase (.variable 2) :=
  Reading.ofCoreSection unitCode outerUnitWitness unitMember rfl
    (unitSection _ point_core_flat (Map.identityMap base)) (unit_section_projects _ point_core_flat _)

private def selectedUnit : Source outerPointReading outerDomain.code (Map.identityMap scope.total) := ⟨rfl⟩

private theorem unit_matches : Matches (reading := outerPointReading) (identityDomain outerDomain)
    (memberInPrefix outerErase unitCode selectedUnit.member) := by
  change PredicateAt.ofWitness outerUnitWitness
      ((memberInPrefix outerErase unitCode unitMember).thenMap (relativeAmbient outerErase unitCode).family.projection) =
    PredicateAt.ofWitness outerUnitWitness (outerPointReading.parameter.thenMap (Map.identityMap base))
  have projects : (memberInPrefix outerErase unitCode unitMember).thenMap
      (relativeAmbient outerErase unitCode).family.projection = Map.identityMap base :=
    Map.equal_of_apply_eq (memberInPrefix_parameter outerErase unitCode unitMember)
  exact congrArg (PredicateAt.ofWitness outerUnitWitness)
    (projects.trans (unit_section_projects _ point_core_flat _).symm)

set_option maxHeartbeats 1600000 in
theorem outer_point_lifts : tryLiftAt outerDomain outerPointReading = some outerPoint := by
  let atPoint := memberInPrefix outerErase unitCode selectedUnit.member
  let shown := lift (identityDomain outerDomain) selectedUnit atPoint
    (identity_site_reads (domain := outerDomain) selectedUnit) unit_matches
  have same : shown.name = outerPoint.lift := by
    apply Map.equal_of_apply_eq
    intro d point
    apply unit_ext _ relative_predicate_unit
    exact congrArg (fun map => map.apply point) (shown.over.trans outerPoint.projects.symm)
  unfold tryLiftAt
  rw [selectedUnit.check_exact]
  dsimp only
  rw (config := { transparency := .default }) [run_lift_exact _ _ _ _ unit_matches]
  change some ⟨unitMember, _, shown.name, shown.over⟩ = some outerPoint
  congr

theorem outer_point_lifts_compatible : tryLiftAtCompatible outerDomain outerPointReading = some outerPoint := by
  simp [tryLiftAtCompatible, outer_point_lifts]

abbrev outerShown := displayedOpening outerDomain outerPoint
abbrev outerShownScope := opened outerDomain outerPoint
abbrev outerShownErase := eraseOpening outerDomain outerPoint
abbrev outerShownReflection := (displayedPointed outerDomain outerPoint).reflexivity
abbrev outerShownArguments := arguments outerShownScope outerExternal outerShownErase
abbrev bodyShown := outerShownArguments.family.total
abbrev bodyShownErase := (retain outerShownScope outerExternal outerShownErase).value
abbrev bodyShownForget : Map bodyShown base :=
  outerShownArguments.family.projection.thenMap (parameter outerDomain outerPoint)

def bodyShownReflection : Map base bodyShown :=
  outerShownReflection.thenMap (localArgument outerShownScope outerExternal outerShownErase (singleton base)).term.name

/-- The displayed reflexivity and the actual external unit argument
    erase to the native section of the opened codomain. -/
theorem body_shown_reflection_native : bodyShownReflection.thenMap bodyShownErase = sectionBody := by
  have selected := local_argument outerShownScope outerExternal outerShownErase (singleton base)
  exact (congrArg outerShownReflection.thenMap selected).trans
    (congrArg (fun map : Map base outerShownScope.total => map.thenMap
      (sourceArgument outerShownScope outerExternal (singleton base)).term.name)
      (erase_reflexivity outerDomain outerPoint))

theorem body_shown_erase_over : bodyShownErase.thenMap forgetBody = bodyShownForget := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg outerBinder.forget.apply
    ((retain outerShownScope outerExternal outerShownErase).over point)

theorem body_shown_reflection_left : bodyShownReflection.thenMap bodyShownForget = Map.identityMap base :=
  calc
    _ = (bodyShownReflection.thenMap bodyShownErase).thenMap forgetBody :=
      congrArg bodyShownReflection.thenMap body_shown_erase_over.symm
    _ = _ := (congrArg (fun map => map.thenMap forgetBody) body_shown_reflection_native).trans section_body_left

private theorem outer_shown_path_unit {d : Nat} (point : outerShown.At d) :
    point = outerShownReflection.apply point.parameter := by
  apply PointedFamily.Based.equal (first := point) (next := outerShownReflection.apply point.parameter) rfl
  have fits := point.along.trans (outerShownReflection.apply point.parameter).along.symm
  apply unit_ext _ relative_predicate_unit
  exact unit_ext _ relative_ambient_unit _ _ fits

theorem outer_shown_reflection_right :
    (parameter outerDomain outerPoint).thenMap outerShownReflection = Map.identityMap outerShown :=
  Map.equal_of_apply_eq fun point => (outer_shown_path_unit point).symm

theorem outer_shown_erase_injective {Q : Context.{0}} {first next : Map Q outerShown}
    (same : first.thenMap outerShownErase = next.thenMap outerShownErase) : first = next := by
  have read : outerShownErase.thenMap outerBinder.forget = parameter outerDomain outerPoint := rfl
  have equal : first.thenMap (parameter outerDomain outerPoint) = next.thenMap (parameter outerDomain outerPoint) :=
    (congrArg first.thenMap read).symm.trans
      ((congrArg (fun map => map.thenMap outerBinder.forget) same).trans (congrArg next.thenMap read))
  exact (congrArg first.thenMap outer_shown_reflection_right).symm.trans
    ((congrArg (fun map => map.thenMap outerShownReflection) equal).trans
      (congrArg next.thenMap outer_shown_reflection_right))

/-- The displayed chart has no extra points beyond the reflexivity
    section and the unique external argument. -/
theorem body_shown_reflection_right : bodyShownForget.thenMap bodyShownReflection = Map.identityMap bodyShown := by
  apply Map.equal_of_apply_eq
  intro d point
  have family : outerShownArguments = units outerShown := by
    exact (congrArg (fun F => F.reindex outerShownErase) (units_reindex outerShownScope.parameters)).trans
      (units_reindex outerShownErase)
  refine unit_ext outerShownArguments family _ _ ?_
  let selected := localArgument outerShownScope outerExternal outerShownErase (singleton base)
  exact (selected.over (outerShownReflection.apply point.1.parameter)).trans (outer_shown_path_unit point.1).symm

/-- Erasure of the displayed opening is invertible. Its inverse first
    forgets the native unit data and then chooses displayed reflexivity. -/
abbrev bodyShownLift : Map bodyScope.total bodyShown := forgetBody.thenMap bodyShownReflection

theorem body_shown_lift_left : bodyShownLift.thenMap bodyShownErase = Map.identityMap bodyScope.total :=
  (congrArg forgetBody.thenMap body_shown_reflection_native).trans section_body_right

theorem body_shown_lift_right : bodyShownErase.thenMap bodyShownLift = Map.identityMap bodyShown :=
  (congrArg (fun map => map.thenMap bodyShownReflection) body_shown_erase_over).trans body_shown_reflection_right

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
