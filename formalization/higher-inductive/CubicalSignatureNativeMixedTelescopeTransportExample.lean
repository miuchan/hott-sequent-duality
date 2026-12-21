import CubicalSignatureNativeMixedTelescopeExample
import CubicalSignatureNativePrefixDisplayPresentation
import CubicalSignatureNativeCompiledBinaryTableExample

namespace NatCubical.Glue.Sections.SignatureNativeMixedTelescopeTransportExample

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentSortDisplays (fibrant pack unpack unpack_pack unpack_projection identitySort toIdentity)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeMixedTelescopeExample (start afterSort firstPoint loop afterLoop lastArity)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff endPosition_restrict)
open SignatureNativePrefixCylinders (forget)
open SignatureNativePrefixExpressions (weaken)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativePrefixUniversePaths (trajectory)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {B : Context.{u}}

private abbrev presentation (B : Context.{u}) := native (start B).paths

/-- The actual earlier universe declares the decoded relative total
    of each native two-sort model. -/
def universeModel (X : Model B) : (afterSort B).models.Obj :=
  ⟨X, fibrant X⟩

def universeArrow {X Y : Model B} (f : Arrow X Y) :
    (afterSort B).models.Hom (universeModel X) (universeModel Y) :=
  ⟨f, (presentation B).endpoint.change f⟩

theorem universe_reads {X Y : Model B} (f : Arrow X Y) :
    ((universeArrow f).value.value).thenMap (unpack Y) = (unpack X).thenMap f.total.value :=
  Map.equal_of_apply_eq fun point => unpack_pack Y (f.total.value.apply ((unpack X).apply point))

/-- The point at an argument of the newly declared universe reads
    its actual relative payload. -/
def point (X : Model B) : (firstPoint B).next.models.Obj where
  old := universeModel X
  value := unpack X
  over := unpack_projection X
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

def pointArrow {X Y : Model B} (f : Arrow X Y) : (firstPoint B).next.models.Hom (point X) (point Y) :=
  ⟨universeArrow f, (universe_reads f).symm⟩

abbrev earlierInput (B : Context.{u}) :=
  weaken (firstPoint B).rule (firstPoint B).evaluation (firstPoint B).input

/-- At every clock the next constructor evaluates to the original
    point at its actual earlier argument. -/
def loopModel (X : Model B) : (afterLoop B).models.Obj where
  old := point X
  value := ((forget (earlierInput B)).map (point X)).thenMap (point X).value
  over := rfl
  onBoundary := rfl

def loopArrow {X Y : Model B} (f : Arrow X Y) : (afterLoop B).models.Hom (loopModel X) (loopModel Y) :=
  ⟨pointArrow f, Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.1) (pointArrow f).preserves⟩

/-- The model category at the end of the existing interpreted mixed telescope. -/
abbrev interpreted (B : Context.{u}) := ((afterLoop B).adjoinUniverse (lastArity B)).models

/-- The last universe is chosen on the actual earlier loop arity,
    after all three preceding interpreted declarations. -/
def finalModel (X : Model B) : (interpreted B).Obj :=
  ⟨loopModel X, unitFamily ((lastArity B).space (loopModel X))⟩

def finalArrow {X Y : Model B} (f : Arrow X Y) :
    (interpreted B).Hom (finalModel X) (finalModel Y) :=
  ⟨loopArrow f, ⟨⟨fun point => ⟨((lastArity B).change (loopArrow f)).apply point.1, PUnit.unit⟩,
    fun point sub => Sigma.ext (((lastArity B).change (loopArrow f)).natural point.1 sub) HEq.rfl⟩, fun _ => rfl⟩⟩

theorem universe_pack_reads {X Y : Model B} (f : Arrow X Y) {d : Nat} (member : X.total.family.total.At d) :
    (universeArrow f).value.value.apply ((pack X).apply member) =
      (pack Y).apply (f.total.value.apply member) :=
  congrArg (fun value => (pack Y).apply (f.total.value.apply value)) (unpack_pack X member)

abbrev loopRule (B : Context.{u}) := (loop (firstPoint B)).rule

/-- The signed rule evaluates the actual chosen point at the earlier
    universe argument. -/
theorem reads_boundary {X : Model B} {d : Nat}
    (probe : (faceContext ((loopRule B).arity.face (point X))).At d) :
    ((loopRule B).boundary (point X)).apply probe = (unpack X).apply probe.val.1 :=
  rfl

def signed (X : Model B) {d : Nat} (member : X.total.family.total.At d) (side : Bool) :
    (faceContext ((loopRule B).arity.face (point X))).At d :=
  ⟨((pack X).apply member, endPosition side), by
    change clockGuard.Holds (⟨endPosition side⟩ : Clock.{u}.At d)
    exact (clockGuard_iff.{u} _).mpr ⟨side, rfl⟩⟩

theorem signed_reads {X : Model B} {d : Nat} (member : X.total.family.total.At d) (side : Bool) :
    ((loopRule B).boundary (point X)).apply (signed X member side) = member :=
  (reads_boundary (signed X member side)).trans (unpack_pack X member)

/-- A strict arrow of the actual preceding model category transports
    every signed probe and its whole member. -/
theorem signed_natural {X Y : Model B} (f : Arrow X Y) {d : Nat}
    (member : X.total.family.total.At d) (side : Bool) :
    ((loopRule B).arity.guardMap (pointArrow f)).apply (signed X member side) =
      signed Y (f.total.value.apply member) side :=
  Subtype.ext (Prod.ext (universe_pack_reads f member) rfl)

/-- A signed original probe is stable under arbitrary exterior substitutions. -/
theorem signed_restrict (X : Model B) {d e : Nat}
    (member : X.total.family.total.At d) (side : Bool) (sub : CubeSub d e) :
    (faceContext ((loopRule B).arity.face (point X))).restrict (signed X member side) sub =
      signed X (X.total.family.total.restrict member sub) side :=
  Subtype.ext (Prod.ext ((pack X).natural member sub) (endPosition_restrict side sub))

abbrev actualPath {X Y : Model B} (f : Arrow X Y) := (firstPoint B).next.paths (pointArrow f)

/-- The whole arity motion contains the whole moving declared-universe
    argument and the weakened external clock, at every probe. -/
theorem reads_arity_motion {X Y : Model B} (f : Arrow X Y) {d : Nat}
    (probe : ((loopRule B).arity.space (actualPath f).apex).At d) :
    (((loop (firstPoint B)).evaluation (pointArrow f)).arityPath.apply probe) =
      ((trajectory (universeArrow f)).apply probe.1, (representable 1).restrict probe.2 CubeSub.weaken) :=
  rfl

/-- Evaluating the moving original guard yields the entire line of the
    actual earlier point chosen at the same moving argument. -/
theorem reads_guard_motion {X Y : Model B} (f : Arrow X Y) {d : Nat}
    (probe : (faceContext ((loopRule B).arity.face (actualPath f).apex)).At d) :
    ((loopRule B).boundary (point Y)).apply
        (((loop (firstPoint B)).evaluation (pointArrow f)).guardPath.apply probe) =
      (actualPath f).totalLine.apply ((actualPath f).apex.value.apply probe.val.1) :=
  congrArg (fun map => map.apply probe) ((loop (firstPoint B)).evaluation (pointArrow f)).guard_value

section Concrete

open SignatureNativeCompiledBinaryTableExample (vertex distinct)

private abbrev base : Context.{0} := SignatureNativeCompiledTableTower.Index

abbrev source : Model base := SignatureNativeCompiledBinaryTableExample.model
abbrev target : Model base := identitySort source.index

/-- An actual native arrow collapses the two Boolean payloads. The
    interpreted declarations above lift that arrow through the entire
    mixed tape. -/
def collapse : Arrow source target :=
  toIdentity source.index ((SignatureNativeUniverseRoofs.category base).id source.index)

theorem collapse_values : collapse.total.value.apply (vertex false) = collapse.total.value.apply (vertex true) :=
  rfl

theorem source_faces_differ (side : Bool) :
    ((loopRule base).boundary (point source)).apply (signed source (vertex false) side) ≠
      ((loopRule base).boundary (point source)).apply (signed source (vertex true) side) := by
  rw [signed_reads, signed_reads]
  exact distinct

/-- The two original guard reads really transport to one target read
    at each original sign. The source readings were distinct. -/
theorem target_faces_agree (side : Bool) :
    ((loopRule base).boundary (point target)).apply
        (((loopRule base).arity.guardMap (pointArrow collapse)).apply (signed source (vertex false) side)) =
      ((loopRule base).boundary (point target)).apply
        (((loopRule base).arity.guardMap (pointArrow collapse)).apply (signed source (vertex true) side)) := by
  rw [signed_natural, signed_natural, signed_reads, signed_reads]
  exact collapse_values

/-- Distinct arguments of the final declared universe sit over the
    actual earlier Boolean-valued point and the original signed clock. -/
def finalVertex (bit side : Bool) : (finalModel source).family.family.total.At 0 :=
  ⟨((pack source).apply (vertex bit), endPosition side), PUnit.unit⟩

theorem finalVertices_differ (side : Bool) : finalVertex false side ≠ finalVertex true side := by
  intro same
  have read := congrArg (fun value => (unpack source).apply value.1.1) same
  exact distinct ((unpack_pack source (vertex false)).symm.trans (read.trans (unpack_pack source (vertex true))))

theorem finalVertices_collapse (side : Bool) :
    (finalArrow collapse).value.value.apply (finalVertex false side) =
      (finalArrow collapse).value.value.apply (finalVertex true side) := by
  have same : (universeArrow collapse).value.value.apply ((pack source).apply (vertex false)) =
      (universeArrow collapse).value.value.apply ((pack source).apply (vertex true)) :=
    (universe_pack_reads collapse (vertex false)).trans
      ((congrArg (pack target).apply collapse_values).trans (universe_pack_reads collapse (vertex true)).symm)
  exact congrArg (fun atUniverse =>
    (⟨(atUniverse, endPosition side), PUnit.unit⟩ : (finalModel target).family.family.total.At 0)) same

/-- The arrow on the final universe of the actual four-declaration
    telescope is genuinely noninjective. -/
theorem finalArrow_noninjective : ¬ Function.Injective (@(finalArrow collapse).value.value.apply 0) :=
  fun injective => finalVertices_differ false (injective (finalVertices_collapse false))

end Concrete

end
end NatCubical.Glue.Sections.SignatureNativeMixedTelescopeTransportExample
