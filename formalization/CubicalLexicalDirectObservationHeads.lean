import CubicalParameterSurfaceOrdinarySynthesis
import CubicalSurfaceCubicalHeads

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.Observation

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {scope : Telescope context count}

/-- Rebuilding a hidden formation changes the displayed type and
section by the very comparison selected by the native reader. -/
def expose (read : InferredMember context) : InferredMember context :=
  let change := Map.identityMap context
  let rebuilt := read.formation.rebuild change
  ⟨rebuilt.value, read.member.rebuilt read.formation change, rebuilt.tree⟩

theorem expose_exact (read : SurfaceReading scope) :
    read.expose.inferredMember = expose read.inferredMember := by
  change InferredMember.mk _ read.expose.member read.expose.formation =
    InferredMember.mk _ (read.member.rebuilt read.formation (Map.identityMap context))
      (read.formation.rebuild (Map.identityMap context)).tree
  rw [read.expose_member]
  rfl

/-- The registry is consulted at the exact two formation trees, even
when the displayed small types coincide. -/
def coerceMember {type : Small context} (registry : Conversions) (expected : Derivation context type)
    (read : InferredMember context) : Option (Section type) :=
  (registry.query read.formation expected).map fun iso => convert iso read.member

def coerceTo {type : Small context} (registry : Conversions) (expected : Derivation context type)
    (read : InferredMember context) : Option (InferredMember context) :=
  (coerceMember registry expected read).map fun member => ⟨type, member, expected⟩

theorem coerceMember_exact {type : Small context} (registry : Conversions) (expected : Derivation context type)
    (read : SurfaceReading scope) :
    (read.coerce registry expected).map SurfaceAt.member = coerceMember registry expected read.inferredMember := by
  unfold SurfaceReading.coerce coerceMember SurfaceReading.inferredMember
  cases registry.query read.formation expected <;> rfl

theorem coerceTo_exact {type : Small context} (registry : Conversions) (expected : Derivation context type)
    (read : SurfaceReading scope) :
    (read.coerce registry expected).map (fun item => item.term.inferredMember) = coerceTo registry expected read.inferredMember := by
  unfold SurfaceReading.coerce coerceTo coerceMember SurfaceReading.inferredMember
  cases registry.query read.formation expected <;> rfl

def pathApplyWritten (scope : Telescope context count) (read : InferredMember context)
    (position : WrittenPosition scope) : Option (InferredMember context) :=
  ((read.restore scope).pathApplyWritten position).map Typed.inferredMember

def pathApply (scope : Telescope context count) (read : InferredMember context)
    (position : Dimension scope.dimensionCount) : Option (InferredMember context) :=
  ((read.restore scope).pathApply position).map Typed.inferredMember

theorem pathApplyWritten_exact (read : SurfaceReading scope) (position : WrittenPosition scope) :
    (read.pathApply position).map SurfaceReading.inferredMember = pathApplyWritten scope read.inferredMember position :=
  read.pathApply_recheck (prior := read.inferredMember.restore scope) position rfl

theorem pathApply_exact (read : SurfaceReading scope) (position : Dimension scope.dimensionCount) :
    (read.pathApplyScoped position).map SurfaceReading.inferredMember = pathApply scope read.inferredMember position :=
  read.pathApplyScoped_recheck (prior := read.inferredMember.restore scope) position rfl

def unglue (scope : Telescope context count) (read : InferredMember context) : Option (InferredMember context) :=
  (read.restore scope).unglueValue.map Typed.inferredMember

theorem unglue_exact (read : SurfaceReading scope) :
    read.unglue.map SurfaceReading.inferredMember = unglue scope read.inferredMember :=
  read.unglue_recheck (prior := read.inferredMember.restore scope) rfl

/-- The dependent product head needed by application, with its actual
domain, codomain, and function section. -/
structure ProductHead (context : Presheaf.{0}) where
  domain : Small context
  codomain : Small domain.family.total
  head : Derivation context domain
  tail : Derivation domain.family.total codomain
  member : Section (domain.pi codomain)

/-- A dependent sum head keeps the codomain over the actual first
component, so the second observation can form its selected fibre. -/
structure SumHead (context : Presheaf.{0}) where
  domain : Small context
  codomain : Small domain.family.total
  head : Derivation context domain
  tail : Derivation domain.family.total codomain
  member : Section (domain.sigma codomain)

def ProductHead.ofSurface (head : SurfaceReading.ProductHead scope) : ProductHead context :=
  ⟨head.domain, head.codomain, head.head, head.tail, head.member⟩

def SumHead.ofSurface (head : SurfaceReading.SumHead scope) : SumHead context :=
  ⟨head.domain, head.codomain, head.head, head.tail, head.member⟩

private def productAt : {type : Small context} → Derivation context type → Section type → Option (ProductHead context)
  | _, .pi first next, member => some ⟨_, _, first, next, member⟩
  | _, _, _ => none

private def sumAt : {type : Small context} → Derivation context type → Section type → Option (SumHead context)
  | _, .sigma first next, member => some ⟨_, _, first, next, member⟩
  | _, _, _ => none

private def visibleProduct (read : InferredMember context) : Option (ProductHead context) :=
  productAt read.formation read.member

private def visibleSum (read : InferredMember context) : Option (SumHead context) :=
  sumAt read.formation read.member

def productHead (read : InferredMember context) : Option (ProductHead context) :=
  match visibleProduct read with
  | some exact => some exact
  | none => visibleProduct (expose read)

def sumHead (read : InferredMember context) : Option (SumHead context) :=
  match visibleSum read with
  | some exact => some exact
  | none => visibleSum (expose read)

private theorem visibleProduct_present (read : SurfaceReading scope) :
    read.visibleProduct.isSome = (visibleProduct read.inferredMember).isSome := by
  cases read with
  | mk type member term =>
    let read := SurfaceReading.ofDecorated term
    change read.visibleProduct.isSome = (productAt read.formation read.member).isSome
    unfold SurfaceReading.visibleProduct SurfaceReading.inferredMember
    -- Abstract the equality argument of the visible matcher before
    -- splitting on the formation, retaining its dependence on the term.
    conv =>
      lhs
      arg 1
      arg 3
      change (show term.read.formation = read.formation from rfl)
    generalize (show term.read.formation = read.formation from rfl) = recorded
    revert recorded
    generalize read.formation = form
    intro recorded
    cases form <;> rfl

private theorem visibleSum_present (read : SurfaceReading scope) :
    read.visibleSum.isSome = (visibleSum read.inferredMember).isSome := by
  cases read with
  | mk type member term =>
    let read := SurfaceReading.ofDecorated term
    change read.visibleSum.isSome = (sumAt read.formation read.member).isSome
    unfold SurfaceReading.visibleSum SurfaceReading.inferredMember
    conv =>
      lhs
      arg 1
      arg 3
      change (show term.read.formation = read.formation from rfl)
    generalize (show term.read.formation = read.formation from rfl) = recorded
    revert recorded
    generalize read.formation = form
    intro recorded
    cases form <;> rfl

private theorem visibleProduct_exact (read : SurfaceReading scope) :
    read.visibleProduct.map (fun found => ProductHead.ofSurface found.val) = visibleProduct read.inferredMember := by
  cases selected : read.visibleProduct with
  | none =>
    have present := visibleProduct_present read
    rw [selected] at present
    cases actual : visibleProduct read.inferredMember with
    | none => rfl
    | some _ => rw [actual] at present; cases present
  | some found =>
    exact congrArg visibleProduct found.property

private theorem visibleSum_exact (read : SurfaceReading scope) :
    read.visibleSum.map (fun found => SumHead.ofSurface found.val) = visibleSum read.inferredMember := by
  cases selected : read.visibleSum with
  | none =>
    have present := visibleSum_present read
    rw [selected] at present
    cases actual : visibleSum read.inferredMember with
    | none => rfl
    | some _ => rw [actual] at present; cases present
  | some found =>
    exact congrArg visibleSum found.property

theorem productHead_exact (read : SurfaceReading scope) :
    read.productHead.map ProductHead.ofSurface = productHead read.inferredMember := by
  unfold SurfaceReading.productHead productHead
  rw [← visibleProduct_exact read]
  cases read.visibleProduct with
  | none =>
    simp only [Option.map_none, Option.map_map, ← expose_exact]
    exact visibleProduct_exact read.expose
  | some found => rfl

theorem sumHead_exact (read : SurfaceReading scope) :
    read.sumHead.map SumHead.ofSurface = sumHead read.inferredMember := by
  unfold SurfaceReading.sumHead sumHead
  rw [← visibleSum_exact read]
  cases read.visibleSum with
  | none =>
    simp only [Option.map_none, Option.map_map, ← expose_exact]
    exact visibleSum_exact read.expose
  | some found => rfl

private def ProductHead.apply (head : ProductHead context) (registry : Conversions)
    (argument : InferredMember context) : Option (InferredMember context) :=
  (coerceMember registry head.head argument).map fun checked =>
    ⟨_, application head.member checked, .pull head.tail checked.member⟩

def apply (registry : Conversions) (function argument : InferredMember context) : Option (InferredMember context) :=
  (productHead function).bind fun head => head.apply registry argument

theorem apply_exact (registry : Conversions) (function argument : SurfaceReading scope) :
    (function.apply registry argument).map SurfaceReading.inferredMember =
      apply registry function.inferredMember argument.inferredMember := by
  unfold SurfaceReading.apply apply
  rw [← productHead_exact function]
  cases function.productHead with
  | none => rfl
  | some actual =>
    simp only [Option.bind_eq_bind, Option.map_some, Option.bind_some]
    unfold SurfaceReading.coerce ProductHead.apply coerceMember ProductHead.ofSurface SurfaceReading.inferredMember
    cases registry.query argument.formation actual.head <;> rfl

private def SumHead.first (selected : SumHead context) : InferredMember context :=
  ⟨_, sigmaFirst selected.member, selected.head⟩

private def SumHead.second (selected : SumHead context) : InferredMember context :=
  ⟨_, sigmaSecond selected.member, .pull selected.tail (sigmaFirst selected.member).member⟩

def first (read : InferredMember context) : Option (InferredMember context) :=
  (sumHead read).map SumHead.first

def second (read : InferredMember context) : Option (InferredMember context) :=
  (sumHead read).map SumHead.second

theorem first_exact (read : SurfaceReading scope) :
    read.first.map SurfaceReading.inferredMember = first read.inferredMember := by
  unfold SurfaceReading.first first
  rw [← sumHead_exact read]
  cases read.sumHead <;> rfl

theorem second_exact (read : SurfaceReading scope) :
    read.second.map SurfaceReading.inferredMember = second read.inferredMember := by
  unfold SurfaceReading.second second
  rw [← sumHead_exact read]
  cases read.sumHead <;> rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.Observation
