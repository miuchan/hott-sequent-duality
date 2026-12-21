import CubicalSignatureNativeFieldTraceComposition

namespace NatCubical.Glue.Sections.SignatureNativeFieldAnchors.Environment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)

universe u

noncomputable section

variable {X Y Z : Context.{u}} {first middle last : Scope.{u}}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  {move : Map X Y} {after : Map Y Z}

/-- Read the actual rank-zero maps of all retained lexical anchors. -/
def vertex (chosen : Environment p q move 0) : SignatureNativeAlgebraFieldMaps.Environment p q move :=
  fun index => (chosen index).map Anchor.vertex

theorem vertex_ofFixed (chosen : SignatureNativeAlgebraFieldMaps.Environment p q move) :
    (ofFixed 0 chosen).vertex = chosen := by
  funext index
  simp only [vertex, ofFixed]
  cases chosen index with
  | none => rfl
  | some anchor => exact congrArg some (Anchor.vertex_ofVertex anchor)

theorem ofFixed_vertex (chosen : Environment p q move 0) : ofFixed 0 chosen.vertex = chosen := by
  funext index
  simp only [vertex, ofFixed]
  cases chosen index with
  | none => rfl
  | some anchor => exact congrArg some (Anchor.ofVertex_vertex anchor)

/-- The fixed composite comes from the actual rank-zero composition
    at the original shared model and lexical host. -/
def thenMapFixed (incoming : SignatureNativeAlgebraFieldMaps.Environment p q move)
    (outgoing : SignatureNativeAlgebraFieldMaps.Environment q r after) (host : Host.{u}) :
    SignatureNativeAlgebraFieldMaps.Environment p r (move.thenMap after) :=
  ((ofFixed 0 incoming).thenMap (ofFixed 0 outgoing) host).vertex

/-- Constantizing the fixed composite is exactly composition at any exterior rank. -/
theorem ofFixed_thenMapFixed (incoming : SignatureNativeAlgebraFieldMaps.Environment p q move)
    (outgoing : SignatureNativeAlgebraFieldMaps.Environment q r after) (host : Host.{u}) (rank : Nat) :
    (ofFixed rank incoming).thenMap (ofFixed rank outgoing) host = ofFixed rank (thenMapFixed incoming outgoing host) := by
  let empty : CubeSub 0 rank := fun coordinate => coordinate.elim0
  let zero := (ofFixed 0 incoming).thenMap (ofFixed 0 outgoing) host
  calc
    (ofFixed rank incoming).thenMap (ofFixed rank outgoing) host =
        ((ofFixed 0 incoming).restrict empty).thenMap ((ofFixed 0 outgoing).restrict empty) host := by
      rw [ofFixed_restrict, ofFixed_restrict]
    _ = zero.restrict empty := (thenMap_restrict _ _ _ empty).symm
    _ = (ofFixed 0 zero.vertex).restrict empty := congrArg (fun chosen => chosen.restrict empty) (ofFixed_vertex zero).symm
    _ = ofFixed rank (thenMapFixed incoming outgoing host) := ofFixed_restrict zero.vertex empty

theorem thenMapFixed_assoc {W : Context.{u}} {final : Scope.{u}} {s : Map W final.total} {lastMove : Map Z W}
    (incoming : SignatureNativeAlgebraFieldMaps.Environment p q move)
    (outgoing : SignatureNativeAlgebraFieldMaps.Environment q r after)
    (finalMap : SignatureNativeAlgebraFieldMaps.Environment r s lastMove) (middleHost lastHost : Host.{u}) :
    thenMapFixed (thenMapFixed incoming outgoing middleHost) finalMap lastHost =
      thenMapFixed incoming (thenMapFixed outgoing finalMap lastHost) middleHost := by
  unfold thenMapFixed
  rw [ofFixed_vertex, ofFixed_vertex, thenMap_assoc]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeFieldAnchors.Environment

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap)

universe u

noncomputable section

variable {X Y Z : Context.{u}} {sourceHost middleHost targetHost : Host.{u}}
  {first middle last : Scope.{u}} {written : RawSignature}
  {leftFields : Fields sourceHost first written} {middleFields : Fields middleHost middle written}
  {rightFields : Fields targetHost last written}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  (left : OverMap (basePrefix leftFields) p) (shared : OverMap (basePrefix middleFields) q)
  (right : OverMap (basePrefix rightFields) r) (move : Map X Y) (after : Map Y Z)
  (incoming : SignatureNativeAlgebraFieldMaps.Environment p q move)
  (outgoing : SignatureNativeAlgebraFieldMaps.Environment q r after)

/-- A pair of complete trace cubes with a fixed incoming environment on each side. -/
def composableTracesOver : Presheaf.{u+2} where
  At rank := (tracesOver left shared move incoming).At rank × (tracesOver shared right after outgoing).At rank
  restrict pair sub := ((tracesOver left shared move incoming).restrict pair.1 sub,
    (tracesOver shared right after outgoing).restrict pair.2 sub)
  identity pair := Prod.ext ((tracesOver left shared move incoming).identity pair.1)
    ((tracesOver shared right after outgoing).identity pair.2)
  compose pair one two := Prod.ext ((tracesOver left shared move incoming).compose pair.1 one two)
    ((tracesOver shared right after outgoing).compose pair.2 one two)
  congruent := by
    intro d e pair one two same
    exact Prod.ext ((tracesOver left shared move incoming).congruent pair.1 same)
      ((tracesOver shared right after outgoing).congruent pair.2 same)

/-- The actual recursive composition restricts to the prescribed environments. -/
def composeTracesOver : Map (composableTracesOver left shared right move after incoming outgoing)
    (tracesOver left right (move.thenMap after) (Environment.thenMapFixed incoming outgoing middleHost)) where
  apply {rank} pair := ⟨(composeTraces left shared right move after).apply (pair.1.val, pair.2.val), by
    change pair.1.val.1.thenMap pair.2.val.1 middleHost = Environment.ofFixed rank (Environment.thenMapFixed incoming outgoing middleHost)
    rw [pair.1.property, pair.2.property, Environment.ofFixed_thenMapFixed]⟩
  natural pair sub := Subtype.ext ((composeTraces left shared right move after).natural (pair.1.val, pair.2.val) sub)

theorem composeTracesOver_underlying {rank : Nat}
    (pair : (composableTracesOver left shared right move after incoming outgoing).At rank) :
    ((composeTracesOver left shared right move after incoming outgoing).apply pair).val =
      (composeTraces left shared right move after).apply (pair.1.val, pair.2.val) :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
