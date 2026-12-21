import CubicalSignatureNativePrefixLoopAttachment

namespace NatCubical.Glue.Sections.SignatureNativePrefixLoopAttachment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeCodeLinePullbacks (Cylinder readLine nameLine name_readLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)

universe u

noncomputable section

variable {A D E T : Context.{u}} {over : Map E A} {over' : Map T D}
  (change : Map A D) (move : Map E T) (first : Loop over) (next : Loop over')

abbrev Loop.pathMap (loop : Loop over) : Map A (paths E) :=
  ⟨loop.asRelative.line, loop.asRelative.natural⟩

private theorem attachment_reads {R : Context.{u}} {first next : Map (attachment A) R}
    (same : (names A).thenMap first = (names A).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  rintro d ⟨parameter, tick⟩
  induction tick using Quot.ind with
  | mk tick => exact congrArg (fun map => map.apply (parameter, tick)) same

private theorem cylinder_reads {R : Context.{u}} {first next : Map (Cylinder A) R}
    (same : ∀ {d} (point : A.At d), (readLine first).value point = (readLine next).value point) : first = next := by
  have paired : nameLine (readLine first) = nameLine (readLine next) := by
    apply Map.equal_of_apply_eq
    rintro d ⟨parameter, tick⟩
    induction tick using Quot.ind with
    | mk tick => exact congrArg (fun name => R.restrict name (substituteNewest (tick 0))) (same parameter)
  exact (name_readLine first).symm.trans (paired.trans (name_readLine next))

private theorem compare_read {d : Nat} (point : A.At d) :
    (readLine ((cylinderMap change).thenMap next.line)).value point =
      (next.pathMap).apply (change.apply point) :=
  congrArg (fun value => next.line.apply (value, Quot.mk CubeEquivalent (fun _ => .literal 0 true)))
    ((change.natural point CubeSub.weaken).symm)

/-- Ordinary maps under the actual attachment are exactly maps
    preserving the whole relative loop over the prescribed base map.
    In particular the point equation follows from either signed end. -/
theorem maps_iff :
    (first.name.value.thenMap move = (mapAlong change).value.thenMap next.name.value) ↔
      ((first.pathMap).thenMap (applyPaths move) = change.thenMap next.pathMap) := by
  have left : (names A).thenMap (first.name.value.thenMap move) = first.line.thenMap move :=
    congrArg (fun map => map.thenMap move) (first.name_line)
  have right : (names A).thenMap ((mapAlong change).value.thenMap next.name.value) =
      (cylinderMap change).thenMap next.line :=
    (congrArg (fun map => map.thenMap next.name.value) (mapAlong_line change)).trans
      (congrArg (cylinderMap change).thenMap next.name_line)
  constructor
  · intro commutes
    have cylinder := left.symm.trans ((congrArg (names A).thenMap commutes).trans right)
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => (readLine map).value point) cylinder).trans (compare_read change next point)
  · intro commutes
    apply attachment_reads
    refine left.trans ((cylinder_reads ?_).trans right.symm)
    intro d point
    exact (congrArg (fun map => map.apply point) commutes).trans (compare_read change next point).symm

end
end NatCubical.Glue.Sections.SignatureNativePrefixLoopAttachment
