import CubicalSignatureAlgebraMapCubes
import CubicalSignatureKaposiKovacsDecodedFields

namespace NatCubical.Glue.Sections.SignatureDecodedFieldCubes

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsDecodedFields (Decoded Field FibreLine)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureLargeApplication (weakenTerm)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (At Parameters forget time)

universe u

noncomputable section

variable {A B X Y Z : Context.{u}} {first : Term A russellUniverse.{u}} {next : Term B russellUniverse.{u}}
  {p : Map X A} {q : Map Y B} {base : Map A B} {rank : Nat}

/-- Map the base of the probe while retaining the same exterior cube. -/
def keepTime {S T : Presheaf.{u}} (map : Map S T) (rank : Nat) : Map (Parameters S rank) (Parameters T rank) where
  apply point := (map.apply point.1, point.2)
  natural point sub := Prod.ext (map.natural point.1 sub) rfl

abbrev FieldMap (base : Map A B) (rank : Nat) :=
  At (source := (⟨A, first.name⟩ : UniverseField.{u})) (target := (⟨B, next.name⟩ : UniverseField.{u})) base rank

section Action

variable (cube : FieldMap (first := first) (next := next) base rank)

/-- An exterior cube of maps acts on the actual decoded point field. -/
def pointImage (source : Field first p) : Field next ((forget X rank).thenMap (p.thenMap base)) :=
  ⟨(keepTime source.value rank).thenMap cube.value, Map.equal_of_apply_eq fun point =>
    (cube.over (source.value.apply point.1, point.2)).trans
      (congrArg base.apply (source.atParameter point.1))⟩

theorem pointImage_value (source : Field first p) {d : Nat} (point : (Parameters X rank).At d) :
    (pointImage cube source).value.apply point = cube.value.apply (source.value.apply point.1, point.2) :=
  rfl

/-- In the new path dimension the external parameters are weakened. The
    member path itself occupies the whole final dimension. -/
def lineProbe (source : FibreLine first p) (rank : Nat) :
    NamedLine (Parameters X rank) (Parameters (Decoded first).total rank) where
  value point := (source.line.value point.1, (representable rank).restrict point.2 CubeSub.weaken)
  natural point sub := Prod.ext (source.line.natural point.1 sub)
    (restrict_weaken_lift (representable rank) point.2 sub)
  endpoint side := keepTime (source.line.endpoint side) rank
  end_at point side := Prod.ext (source.line.end_at point.1 side)
    (restrict_weaken_close (representable rank) point.2 side)

/-- Act on the complete member identity in the original decoded family. -/
def lineImage (source : FibreLine first p) : FibreLine next ((forget X rank).thenMap (p.thenMap base)) where
  line := (lineProbe source rank).map cube.value
  over point := (cube.over _).trans ((congrArg base.apply (source.over point.1)).trans
    (base.natural (p.apply point.1) CubeSub.weaken).symm)

theorem lineImage_value (source : FibreLine first p) {d : Nat} (point : (Parameters X rank).At d) :
    (lineImage cube source).line.value point =
      cube.value.apply (source.line.value point.1, (representable rank).restrict point.2 CubeSub.weaken) :=
  rfl

theorem lineImage_endpoint (source : FibreLine first p) (side : Bool) :
    (lineImage cube source).endpoint side = pointImage cube (source.endpoint side) :=
  Graph.ext rfl

theorem pointImage_pull (source : Field first p) (along : Map Z X) :
    pointImage cube (source.pull along) = (pointImage cube source).pull (keepTime along rank) :=
  Graph.ext rfl

theorem lineImage_pull (source : FibreLine first p) (along : Map Z X) :
    lineImage cube (source.pull along) = (lineImage cube source).pull (keepTime along rank) :=
  FibreLine.ext_cubes fun _ => rfl

variable {degree : Nat} (sub : CubeSub rank degree)

theorem pointImage_restrict (source : Field first p) :
    pointImage (SignatureAlgebraMapCubes.restrict cube sub) source =
      (pointImage cube source).pull (time X sub) :=
  Graph.ext rfl

theorem lineImage_restrict (source : FibreLine first p) :
    lineImage (SignatureAlgebraMapCubes.restrict cube sub) source =
      (lineImage cube source).pull (time X sub) :=
  FibreLine.ext_cubes fun point => congrArg cube.value.apply
    (Prod.ext rfl ((cubeMap sub).natural point.2 CubeSub.weaken).symm)

end Action

section Preservation

variable (cube : FieldMap (first := first) (next := next) base rank) (change : Map X Y)

/-- Equality of the native point names for all generalized exterior parameters. -/
def PointPreserves (source : Field first p) (target : Field next q) : Prop :=
  ∀ {d} (point : (Parameters X rank).At d),
    (pointImage cube source).value.apply point = target.value.apply (change.apply point.1)

/-- Equality of the whole native path cubes, with both signed endpoints visible. -/
def LinePreserves (source : FibreLine first p) (target : FibreLine next q) : Prop :=
  ∀ {d} (point : (Parameters X rank).At d),
    (lineImage cube source).line.value point = target.line.value (change.apply point.1)

theorem PointPreserves.name {source : Field first p} {target : Field next q}
    (agrees : PointPreserves cube change source target) :
    (pointImage cube source).value = ((forget X rank).thenMap change).thenMap target.value :=
  Map.equal_of_apply_eq agrees

theorem LinePreserves.endpoint {source : FibreLine first p} {target : FibreLine next q}
    (agrees : LinePreserves cube change source target) (side : Bool) :
    PointPreserves cube change (source.endpoint side) (target.endpoint side) := by
  intro d point
  have selected := (lineImage cube source).line.end_at point side
  change (pointImage cube (source.endpoint side)).value.apply point = (target.endpoint side).value.apply (change.apply point.1)
  exact selected.symm.trans ((congrArg (fun line => (Decoded next).total.restrict line (CubeSub.close side)) (agrees point)).trans
    (target.line.end_at (change.apply point.1) side))

/-- Reading both actual small identity proofs recovers the compared
    ambient path, not merely the two endpoint fields. -/
theorem LinePreserves.proof_reads {source : FibreLine first p} {target : FibreLine next q}
    (agrees : LinePreserves cube change source target) {d : Nat} (point : (Parameters X rank).At d) :
    cube.value.apply
      ((SignatureLexical.decodedMap p first.name).value.apply
        (source.identity.proofDecode.apply (source.proof.term.name.apply point.1)).2.value,
        (representable rank).restrict point.2 CubeSub.weaken) =
    (SignatureLexical.decodedMap q next.name).value.apply
      (target.identity.proofDecode.apply (target.proof.term.name.apply (change.apply point.1))).2.value :=
  (congrArg (fun line => cube.value.apply (line, (representable rank).restrict point.2 CubeSub.weaken))
    (source.proof_reads point.1)).trans ((agrees point).trans (target.proof_reads (change.apply point.1)).symm)

theorem pointPreserves_restrict {degree : Nat} (sub : CubeSub rank degree)
    {source : Field first p} {target : Field next q} (agrees : PointPreserves cube change source target) :
    PointPreserves (SignatureAlgebraMapCubes.restrict cube sub) change source target :=
  fun point => agrees ((time X sub).apply point)

theorem linePreserves_restrict {degree : Nat} (sub : CubeSub rank degree)
    {source : FibreLine first p} {target : FibreLine next q} (agrees : LinePreserves cube change source target) :
    LinePreserves (SignatureAlgebraMapCubes.restrict cube sub) change source target := by
  intro d point
  exact (congrArg (fun line : FibreLine next _ => line.line.value point) (lineImage_restrict cube sub source)).trans
    (agrees ((time X sub).apply point))

end Preservation

section Charts

variable {source target : UniverseField.{u}} {advance : Map source.base target.base}
  (cube : At (source := source) (target := target) advance rank)
  {C D : Context.{u}} (sourceChart : Map C source.base) (targetChart : Map D target.base) (change : Map C D)
  (square : sourceChart.thenMap advance = change.thenMap targetChart)

private def overChart : At (source := source.pull sourceChart) (target := target) (change.thenMap targetChart) rank where
  value := (SignatureAlgebraMapCubes.thenMap (SignatureAlgebraMapCubes.constant (source.projection sourceChart)) cube).value
  over point := ((SignatureAlgebraMapCubes.thenMap (SignatureAlgebraMapCubes.constant (source.projection sourceChart)) cube).over point).trans
    (congrArg (fun named => named.apply ((source.pull sourceChart).over.apply point.1)) square)

/-- Pull the family-map cube to the actual named source and target codes in a
    commuting chart. The exterior coordinates remain present. -/
def rebase : At (source := source.pull sourceChart) (target := target.pull targetChart) change rank :=
  SignatureAlgebraMapCubes.factor (source := source.pull sourceChart) (target := target)
    targetChart change (overChart cube sourceChart targetChart change square)

theorem rebase_projects {d : Nat} (point : (Parameters (source.pull sourceChart).family.family.total rank).At d) :
    (target.projection targetChart).value.apply ((rebase cube sourceChart targetChart change square).value.apply point) =
      cube.value.apply ((source.projection sourceChart).value.apply point.1, point.2) :=
  congrArg (fun map => map.value.apply point)
    (SignatureAlgebraMapCubes.factor_projection (source := source.pull sourceChart) (target := target)
      targetChart change (overChart cube sourceChart targetChart change square))

theorem rebase_restrict {degree : Nat} (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (rebase cube sourceChart targetChart change square) sub =
      rebase (SignatureAlgebraMapCubes.restrict cube sub) sourceChart targetChart change square := by
  unfold rebase
  refine (SignatureAlgebraMapCubes.factor_restrict (source := source.pull sourceChart) (target := target)
    targetChart change _ sub).trans ?_
  exact congrArg (SignatureAlgebraMapCubes.factor (source := source.pull sourceChart) (target := target) targetChart change)
    (FamilyMap.equal_of_value_eq fun _ => rfl)

end Charts

section ChartPreservation

variable (cube : FieldMap (first := first) (next := next) base rank)
  {C D : Context.{u}} (sourceChart : Map C A) (targetChart : Map D B) (change : Map C D)
  (square : sourceChart.thenMap base = change.thenMap targetChart)
  (sourceSample : Map X C) (targetSample : Map Y D) (along : Map X Y)
  (samples : sourceSample.thenMap change = along.thenMap targetSample)

include samples

theorem pointPreserves_rebase_iff (source : Field first (sourceSample.thenMap sourceChart))
    (target : Field next (targetSample.thenMap targetChart)) :
    PointPreserves (rebase cube sourceChart targetChart change square) along
      (source.pullBase sourceChart sourceSample) (target.pullBase targetChart targetSample) ↔
      PointPreserves cube along source target := by
  let moved : FieldMap (first := weakenTerm sourceChart first) (next := weakenTerm targetChart next) change rank :=
    rebase cube sourceChart targetChart change square
  have projected {d : Nat} (point : (Parameters X rank).At d) :
      (SignatureLexical.decodedMap targetChart next.name).value.apply
        ((pointImage (next := weakenTerm targetChart next) moved (source.pullBase sourceChart sourceSample)).value.apply point) =
      (pointImage cube source).value.apply point :=
    (rebase_projects cube sourceChart targetChart change square (((source.pullBase sourceChart sourceSample).value.apply point.1), point.2)).trans
      (congrArg (fun value => cube.value.apply (value, point.2))
        (congrArg (fun map => map.apply point.1) (Field.pullBase_reads sourceChart sourceSample source)))
  have targetProjects {d : Nat} (point : X.At d) :
      (SignatureLexical.decodedMap targetChart next.name).value.apply ((target.pullBase targetChart targetSample).value.apply (along.apply point)) =
        target.value.apply (along.apply point) :=
    congrArg (fun map => map.apply (along.apply point)) (Field.pullBase_reads targetChart targetSample target)
  constructor
  · intro preserved d point
    exact (projected point).symm.trans
      ((congrArg (SignatureLexical.decodedMap targetChart next.name).value.apply (preserved point)).trans (targetProjects point.1))
  · intro preserved d point
    apply (SignatureLexical.decodedLift targetChart next.name).ext
    · exact ((pointImage (next := weakenTerm targetChart next) moved (source.pullBase sourceChart sourceSample)).atParameter point).trans
        ((congrArg (fun named => named.apply point.1) samples).trans
          ((target.pullBase targetChart targetSample).atParameter (along.apply point.1)).symm)
    · exact (projected point).trans ((preserved point).trans (targetProjects point.1).symm)

theorem linePreserves_rebase_iff (source : FibreLine first (sourceSample.thenMap sourceChart))
    (target : FibreLine next (targetSample.thenMap targetChart)) :
    LinePreserves (rebase cube sourceChart targetChart change square) along
      (source.pullBase sourceChart sourceSample) (target.pullBase targetChart targetSample) ↔
      LinePreserves cube along source target := by
  let moved : FieldMap (first := weakenTerm sourceChart first) (next := weakenTerm targetChart next) change rank :=
    rebase cube sourceChart targetChart change square
  have projected {d : Nat} (point : (Parameters X rank).At d) :
      (SignatureLexical.decodedMap targetChart next.name).value.apply
        ((lineImage (next := weakenTerm targetChart next) moved (source.pullBase sourceChart sourceSample)).line.value point) =
      (lineImage cube source).line.value point :=
    (rebase_projects cube sourceChart targetChart change square (((source.pullBase sourceChart sourceSample).line.value point.1),
      (representable rank).restrict point.2 CubeSub.weaken)).trans
      (congrArg (fun value => cube.value.apply (value, (representable rank).restrict point.2 CubeSub.weaken))
        (FibreLine.pullBase_reads sourceChart sourceSample source point.1))
  constructor
  · intro preserved d point
    exact (projected point).symm.trans
      ((congrArg (SignatureLexical.decodedMap targetChart next.name).value.apply (preserved point)).trans
        (FibreLine.pullBase_reads targetChart targetSample target (along.apply point.1)))
  · intro preserved d point
    apply (SignatureLexical.decodedLift targetChart next.name).ext
    · exact ((lineImage (next := weakenTerm targetChart next) moved (source.pullBase sourceChart sourceSample)).over point).trans
        ((congrArg (fun named => D.restrict (named.apply point.1) CubeSub.weaken) samples).trans
          ((target.pullBase targetChart targetSample).over (along.apply point.1)).symm)
    · exact (projected point).trans ((preserved point).trans
        (FibreLine.pullBase_reads targetChart targetSample target (along.apply point.1)).symm)

end ChartPreservation

end

end NatCubical.Glue.Sections.SignatureDecodedFieldCubes
