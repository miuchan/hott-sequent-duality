import CubicalSignatureNativeMovingLowerPaths

namespace NatCubical.Glue.Sections.SignatureNativeCodeLinePathRestrictions

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeMovingLowerPaths (trajectory nameMap_trajectory lower_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths endpoint)

universe u

noncomputable section

variable {S T A B : Context.{u}} (oldLine : NaturalTypeLine S A) (newLine : NaturalTypeLine T B)
  (site : Map T S) (ambient : Map B A) (whole : ∀ {d} (point : T.At d),
    ambient.apply (newLine.line point) = oldLine.line (site.apply point))
  (family : Model A)
  (oldCap : Map S (oldLine.endType family false).family.total)
  (newCap : Map T (newLine.endType (family.reindex ambient) false).family.total)
  (oldAt : oldCap.thenMap (oldLine.endType family false).family.projection = Map.identityMap S)
  (newAt : newCap.thenMap (newLine.endType (family.reindex ambient) false).family.projection = Map.identityMap T)

private abbrev newFamily := family.reindex ambient
private abbrev ambientMap := (family.family.reindexFamilyMap ambient).value
private abbrev ambientLift := family.family.reindexLift ambient
private abbrev oldLower := SignatureNativeMovingLowerPaths.model oldLine family oldCap oldAt
private abbrev newLower := SignatureNativeMovingLowerPaths.model newLine (newFamily ambient family) newCap newAt
private abbrev oldEnd := (oldLine.endInclude family false).value
private abbrev newEnd := (newLine.endInclude (newFamily ambient family) false).value

variable (capReads : (newCap.thenMap (newEnd newLine ambient family)).thenMap (ambientMap ambient family) =
  site.thenMap (oldCap.thenMap (oldEnd oldLine family)))

include whole in
private theorem line_at {d : Nat} (point : (newLower newLine ambient family newCap newAt).family.total.At d) :
    ((ambientMap ambient family).apply ((trajectory newLine (newFamily ambient family) newCap).apply point)).1 =
      oldLine.line (site.apply point.1) :=
  whole point.1

include capReads in
private theorem lower_at {d : Nat} (point : (newLower newLine ambient family newCap newAt).family.total.At d) :
    (endpoint family.family.total false).apply
      ((ambientMap ambient family).apply ((trajectory newLine (newFamily ambient family) newCap).apply point)) =
        (oldEnd oldLine family).apply (oldCap.apply (site.apply point.1)) :=
  ((ambientMap ambient family).natural ((trajectory newLine (newFamily ambient family) newCap).apply point)
    (CubeSub.close false)).trans
      ((congrArg (ambientMap ambient family).apply (lower_reads newLine (newFamily ambient family) newCap point)).trans
        (congrArg (fun map => map.apply point.1) capReads))

/-- Read the entire newly indexed trajectory in the original ambient
    family, with its original lower value and projected base line. -/
def compare : FamilyMap (newLower newLine ambient family newCap newAt).family.projection
    (oldLower oldLine family oldCap oldAt).family.projection site where
  value := (SignatureNativeMovingLowerPaths.nameMap oldLine family oldCap oldAt ((newLower newLine ambient family newCap newAt).family.projection.thenMap site)
    ((trajectory newLine (newFamily ambient family) newCap).thenMap (applyPaths (ambientMap ambient family)))
    (line_at oldLine newLine site ambient whole family newCap newAt)
    (lower_at oldLine newLine site ambient family oldCap newCap newAt capReads)).value
  over _ := rfl

theorem compare_trajectory :
    (compare oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads).value.thenMap
        (trajectory oldLine family oldCap) =
      (trajectory newLine (newFamily ambient family) newCap).thenMap (applyPaths (ambientMap ambient family)) :=
  Map.equal_of_apply_eq (nameMap_trajectory oldLine family oldCap oldAt
    ((newLower newLine ambient family newCap newAt).family.projection.thenMap site)
    ((trajectory newLine (newFamily ambient family) newCap).thenMap (applyPaths (ambientMap ambient family)))
    (line_at oldLine newLine site ambient whole family newCap newAt)
    (lower_at oldLine newLine site ambient family oldCap newCap newAt capReads))

theorem compare_upper :
    ((compare oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads).value.thenMap
      (SignatureNativeMovingLowerPaths.last oldLine family oldCap oldAt).value).thenMap (oldLine.endInclude family true).value =
    ((SignatureNativeMovingLowerPaths.last newLine (newFamily ambient family) newCap newAt).value.thenMap
      (newLine.endInclude (newFamily ambient family) true).value).thenMap (ambientMap ambient family) := by
  apply Map.equal_of_apply_eq
  intro d point
  have same := congrArg (fun map => map.apply point)
    (compare_trajectory oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads)
  exact (SignatureNativeMovingLowerPaths.last_reads oldLine family oldCap oldAt _).trans
    ((congrArg (endpoint family.family.total true).apply same).trans
      (((ambientMap ambient family).natural ((trajectory newLine (newFamily ambient family) newCap).apply point)
        (CubeSub.close true)).trans
        (congrArg (ambientMap ambient family).apply
          (SignatureNativeMovingLowerPaths.last_reads newLine (newFamily ambient family) newCap newAt point).symm)))

private abbrev originalPoint {d : Nat} (point : (oldLower oldLine family oldCap oldAt).family.total.At d) :=
  (trajectory oldLine family oldCap).apply point

private def liftedWhole {d : Nat} (name : T.At d) (point : (oldLower oldLine family oldCap oldAt).family.total.At d)
    (over : point.1 = site.apply name) : (newFamily ambient family).family.total.At (d+1) :=
  (ambientLift ambient family).lift (newLine.line name) (originalPoint oldLine family oldCap oldAt point)
    ((congrArg oldLine.line over).trans (whole name).symm)

private theorem lifted_ambient {d : Nat} (name : T.At d) (point : (oldLower oldLine family oldCap oldAt).family.total.At d)
    (over : point.1 = site.apply name) :
    (liftedWhole oldLine newLine site ambient whole family oldCap oldAt name point over).1 = newLine.line name :=
  (ambientLift ambient family).lift_parameter (newLine.line name)
    (originalPoint oldLine family oldCap oldAt point) ((congrArg oldLine.line over).trans (whole name).symm)

private theorem lifted_value {d : Nat} (name : T.At d) (point : (oldLower oldLine family oldCap oldAt).family.total.At d)
    (over : point.1 = site.apply name) :
    (ambientMap ambient family).apply (liftedWhole oldLine newLine site ambient whole family oldCap oldAt name point over) =
      originalPoint oldLine family oldCap oldAt point :=
  (ambientLift ambient family).lift_value (newLine.line name)
    (originalPoint oldLine family oldCap oldAt point) ((congrArg oldLine.line over).trans (whole name).symm)

include capReads newAt in
private theorem lifted_cap {d : Nat} (name : T.At d) (point : (oldLower oldLine family oldCap oldAt).family.total.At d)
    (over : point.1 = site.apply name) :
    (endpoint (newFamily ambient family).family.total false).apply
        (liftedWhole oldLine newLine site ambient whole family oldCap oldAt name point over) =
      (newEnd newLine ambient family).apply (newCap.apply name) := by
  apply (ambientLift ambient family).ext
  · exact (congrArg (fun value => B.restrict value (CubeSub.close false))
      (lifted_ambient oldLine newLine site ambient whole family oldCap oldAt name point over)).trans
        (((newLine.endInclude (newFamily ambient family) false).over (newCap.apply name)).trans
          (congrArg (newLine.endMap false).apply (congrArg (fun map => map.apply name) newAt))).symm
  · exact ((ambientMap ambient family).natural
      (liftedWhole oldLine newLine site ambient whole family oldCap oldAt name point over) (CubeSub.close false)).symm.trans
      ((congrArg (endpoint family.family.total false).apply
        (lifted_value oldLine newLine site ambient whole family oldCap oldAt name point over)).trans
        ((lower_reads oldLine family oldCap point).trans
          ((congrArg (fun value => (oldEnd oldLine family).apply (oldCap.apply value)) over).trans
            (congrArg (fun map => map.apply name) capReads).symm)))

/-- The comparison of the actual chosen moving displays is Cartesian on
    complete proof objects, with no need to discard the lower cap. -/
def compareLift : (compare oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads).Lift where
  lift name point over :=
    SignatureNativeMovingLowerPaths.name newLine (newFamily ambient family) newCap newAt name
      (liftedWhole oldLine newLine site ambient whole family oldCap oldAt name point over)
      (lifted_ambient oldLine newLine site ambient whole family oldCap oldAt name point over)
      (lifted_cap oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads name point over)
  lift_parameter _ _ _ := rfl
  lift_value name point over := by
    apply SignatureNativeMovingLowerPaths.ext oldLine family oldCap
    · exact over.symm
    · let x := SignatureNativeMovingLowerPaths.name newLine (newFamily ambient family) newCap newAt name
        (liftedWhole oldLine newLine site ambient whole family oldCap oldAt name point over)
        (lifted_ambient oldLine newLine site ambient whole family oldCap oldAt name point over)
        (lifted_cap oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads name point over)
      exact (congrArg (fun map => map.apply x)
        (compare_trajectory oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads)).trans
        ((congrArg (ambientMap ambient family).apply (SignatureNativeMovingLowerPaths.trajectory_name _ _ _ _ _ _ _ _)).trans
          (lifted_value oldLine newLine site ambient whole family oldCap oldAt name point over))
  ext {d} {x y} sameBase sameWhole := by
    apply SignatureNativeMovingLowerPaths.ext newLine (newFamily ambient family) newCap sameBase
    apply (ambientLift ambient family).ext
    · exact congrArg newLine.line sameBase
    · let names := compare_trajectory oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads
      exact (congrArg (fun map => map.apply x) names).symm.trans
        ((congrArg (trajectory oldLine family oldCap).apply sameWhole).trans (congrArg (fun map => map.apply y) names))
private theorem cast_value {T U : Type u} (same : T = U) (value : T) : HEq (cast same value) value := by
  cases same
  rfl

private theorem subtype_tests {A B : Type u} (same : A = B) (left : A → Prop) (right : B → Prop)
    (agrees : ∀ x y, HEq x y → (left x ↔ right y)) : HEq left right := by
  cases same
  exact heq_of_eq (funext (fun value => propext (agrees value value HEq.rfl)))

private theorem subtype_eq {A B : Type u} (same : A = B) (left : A → Prop) (right : B → Prop)
    (agrees : ∀ x y, HEq x y → (left x ↔ right y)) : Subtype left = Subtype right := by
  cases same
  exact congrArg Subtype (eq_of_heq (subtype_tests rfl left right agrees))

private theorem subtype_values {A B : Type u} (same : A = B) {left : A → Prop} {right : B → Prop}
    (agrees : ∀ x y, HEq x y → (left x ↔ right y)) {x : Subtype left} {y : Subtype right}
    (equal : HEq x y) : HEq x.val y.val := by
  cases same
  have tests := eq_of_heq (subtype_tests rfl left right agrees)
  cases tests
  exact heq_of_eq (congrArg Subtype.val (eq_of_heq equal))

private theorem subtype_members {A B : Type u} (same : A = B) {left : A → Prop} {right : B → Prop}
    (agrees : ∀ x y, HEq x y → (left x ↔ right y)) {x : Subtype left} {y : Subtype right}
    (equal : HEq x.val y.val) : HEq x y := by
  cases same
  have tests := eq_of_heq (subtype_tests rfl left right agrees)
  cases tests
  exact heq_of_eq (Subtype.ext (eq_of_heq equal))

private abbrev lowerSide (line : NaturalTypeLine S A) (family : Model A) :=
  SignatureNativeLinePathSpans.atEnd line family false

include whole in
private theorem endpoint_pairs {d : Nat} (name : T.At d)
    (val : (SignatureNativeLinePathSpans.displayed newLine (newFamily ambient family)).fibre name) :
    (ambientMap ambient family).apply
          ((newEnd newLine ambient family).apply ((lowerSide newLine (newFamily ambient family)).value.apply ⟨name, val⟩)) =
      (oldEnd oldLine family).apply ((lowerSide oldLine family).value.apply
        ⟨site.apply name, cast (congrArg family.family.fibre (whole name)) val⟩) := by
  let first := SignatureNativeLinePathSpans.trajectory newLine (newFamily ambient family) |>.apply ⟨name, val⟩
  let second := SignatureNativeLinePathSpans.trajectory oldLine family |>.apply
    ⟨site.apply name, cast (congrArg family.family.fibre (whole name)) val⟩
  have agrees : (ambientMap ambient family).apply first = second :=
    Sigma.ext (whole name) (cast_value _ _).symm
  exact (congrArg (ambientMap ambient family).apply
      (SignatureNativeLinePathSpans.atEnd_value newLine (newFamily ambient family) false ⟨name, val⟩)).trans
    (((ambientMap ambient family).natural first (CubeSub.close false)).symm.trans
      ((congrArg (endpoint family.family.total false).apply agrees).trans
        (SignatureNativeLinePathSpans.atEnd_value oldLine family false
          ⟨site.apply name, cast (congrArg family.family.fibre (whole name)) val⟩).symm))

private abbrev Fit {S A : Context.{u}} (line : NaturalTypeLine S A) (type : Model A)
    (cap : Map S (line.endType type false).family.total) {d : Nat} (point : S.At d)
    (member : (SignatureNativeLinePathSpans.displayed line type).fibre point) : Prop :=
  (lowerSide line type).value.apply ⟨point, member⟩ = cap.apply point

include whole capReads newAt oldAt in
private theorem fits_agree {d : Nat} (name : T.At d)
    (fresh : (SignatureNativeLinePathSpans.displayed newLine (newFamily ambient family)).fibre name)
    (prior : (SignatureNativeLinePathSpans.displayed oldLine family).fibre (site.apply name))
    (same : HEq fresh prior) :
    Fit newLine (newFamily ambient family) newCap name fresh ↔ Fit oldLine family oldCap (site.apply name) prior := by
  have named : cast (congrArg family.family.fibre (whole name)) fresh = prior :=
    eq_of_heq ((cast_value _ _).trans same)
  subst prior
  constructor
  · intro strict
    apply (oldLine.endLift family false).ext
    · exact (congrArg (fun map => map.apply (site.apply name)) oldAt).symm
    · exact (endpoint_pairs oldLine newLine site ambient whole family name fresh).symm.trans
        ((congrArg (fun value => (ambientMap ambient family).apply ((newEnd newLine ambient family).apply value)) strict).trans
          (congrArg (fun map => map.apply name) capReads))
  · intro strict
    apply (newLine.endLift (newFamily ambient family) false).ext
    · exact (congrArg (fun map => map.apply name) newAt).symm
    · apply (ambientLift ambient family).ext
      · exact (congrArg (newLine.endMap false).apply (congrArg (fun map => map.apply name) newAt)).symm
      · exact (endpoint_pairs oldLine newLine site ambient whole family name fresh).trans
          ((congrArg (oldEnd oldLine family).apply strict).trans
            (congrArg (fun map => map.apply name) capReads).symm)

include whole capReads in
/-- The actual compact fibres are literally equal after base change.
    This keeps the real whole path payload and its fixed lower guard. -/
theorem fibre_eq {d : Nat} (name : T.At d) :
    (newLower newLine ambient family newCap newAt).family.fibre name =
      (oldLower oldLine family oldCap oldAt).family.fibre (site.apply name) :=
  subtype_eq (congrArg family.family.fibre (whole name))
    (Fit newLine (newFamily ambient family) newCap name) (Fit oldLine family oldCap (site.apply name))
    (fits_agree oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads name)

private theorem payload_restrict {G H : Context.{u}} (line : NaturalTypeLine G H) (type : Model H)
    (cap : Map G (line.endType type false).family.total) {d e : Nat} {name : G.At d}
    (value : Subtype (Fit line type cap name)) (sub : CubeSub d e) :
    HEq ((SignatureNativeMovingLowerPaths.displayed line type cap).restrict value sub).val
      (type.family.restrict value.val sub.lift) :=
  cast_value _ _

private theorem fixed_payload {G H : Context.{u}} (line : NaturalTypeLine G H) (type : Model H)
    (cap : Map G (line.endType type false).family.total) {d : Nat} {prior next : G.At d}
    (name : prior = next) {x : Subtype (Fit line type cap prior)} {y : Subtype (Fit line type cap next)}
    (same : HEq x y) : HEq x.val y.val := by
  cases name
  exact heq_of_eq (congrArg Subtype.val (eq_of_heq same))

include whole capReads in
/-- Strict comparison of the full compact displayed families, including
    restrictions in all signed and mixed dimensions. -/
theorem displayed_eq :
    (newLower newLine ambient family newCap newAt).family =
      (oldLower oldLine family oldCap oldAt).family.reindex site := by
  refine Displayed.ext_fields (fibre_eq oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads) ?_
  intro d e name x y agrees sub
  let old := (oldLower oldLine family oldCap oldAt).family
  let fresh := (newLower newLine ambient family newCap newAt).family
  let next := T.restrict name sub
  have equal := subtype_values (congrArg family.family.fibre (whole name))
    (fits_agree oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads name) agrees
  apply subtype_members (congrArg family.family.fibre (whole next))
    (fits_agree oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads next)
  exact (payload_restrict newLine (newFamily ambient family) newCap x sub).trans
    (((family.family.reindex_restrict_heq ambient x.val sub.lift).trans
      (family.family.restrict_heq (whole name) equal sub.lift)).trans
        ((payload_restrict oldLine family oldCap y sub).symm.trans
          (fixed_payload oldLine family oldCap (site.natural name sub)
            (old.reindex_restrict_heq site y sub).symm)))

/-- The Cartesian naming map agrees with the literal reindex projection
    on the identical compact payload. -/
theorem compare_reindex_maps {d : Nat} (parameter : T.At d)
    (x : (newLower newLine ambient family newCap newAt).family.fibre parameter)
    (y : ((oldLower oldLine family oldCap oldAt).family.reindex site).fibre parameter)
    (same : HEq x y) :
    (compare oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads).value.apply
        ⟨parameter, x⟩ =
      ((oldLower oldLine family oldCap oldAt).family.reindexFamilyMap site).value.apply ⟨parameter, y⟩ := by
  apply SignatureNativeMovingLowerPaths.ext oldLine family oldCap
  · rfl
  · have trajectories :
        (⟨ambient.apply (newLine.line parameter), x.val⟩ : family.family.total.At (d+1)) =
          ⟨oldLine.line (site.apply parameter), y.val⟩ :=
      Sigma.ext (whole parameter) (subtype_values (congrArg family.family.fibre (whole parameter))
        (fits_agree oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads parameter) same)
    exact (congrArg (fun map => map.apply ⟨parameter, x⟩)
      (compare_trajectory oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads)).trans trajectories

/-- Exact preservation of the chosen Kan operation suffices for strict
    equality of the complete fibrant models. -/
theorem strict_of_preserves (preserves :
    (compare oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads).Preserves
      (newLower newLine ambient family newCap newAt).kan (oldLower oldLine family oldCap oldAt).kan) :
    newLower newLine ambient family newCap newAt = (oldLower oldLine family oldCap oldAt).reindex site :=
  (oldLower oldLine family oldCap oldAt).equal_over
    (displayed_eq oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads)
    (compare oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads)
    ((oldLower oldLine family oldCap oldAt).family.reindexFamilyMap site)
    (compare_reindex_maps oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads)
    (compareLift oldLine newLine site ambient whole family oldCap newCap oldAt newAt capReads)
    preserves ((oldLower oldLine family oldCap oldAt).reindex_preserves site)


end
end NatCubical.Glue.Sections.SignatureNativeCodeLinePathRestrictions
