import CubicalSignatureNativeCodeLinePullbacks
import CubicalSignatureNativeUniverseEquivalenceRoofs

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineGeometry

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (LargePathAt)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap nameLine readLine name_readLine lineFamily)
open SignatureNativeAlgebraMaps (IdentityField)
open SignatureNativeUniverseRoofs (Model)
open SignatureBoundUniverseReplay (namedCodeProof namedCodeProof_reads)

universe u

noncomputable section

variable {A B D : Context.{u}}

/-- Change the actual first coordinate and retain the whole clock. -/
def cylinderMap (change : Map A B) : Map (Cylinder A) (Cylinder B) where
  apply point := (change.apply point.1, point.2)
  natural point sub := Prod.ext (change.natural point.1 sub) rfl

theorem cylinder_endpoint (change : Map A B) (side : Bool) :
    (endpointMap A side).thenMap (cylinderMap change) = change.thenMap (endpointMap B side) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem cylinder_id (A : Context.{u}) : cylinderMap (Map.identityMap A) = Map.identityMap (Cylinder A) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem cylinder_comp (first : Map A B) (next : Map B D) :
    cylinderMap (first.thenMap next) = (cylinderMap first).thenMap (cylinderMap next) :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem line_ext {first next : NamedLine A D}
    (whole : ∀ {d} (point : A.At d), first.value point = next.value point)
    (ends : first.endpoint = next.endpoint) : first = next := by
  have names : @first.value = @next.value := funext fun _ => funext whole
  cases first
  cases next
  cases names
  cases ends
  rfl

/-- Reading the generic clock after naming reconstructs the complete
    original natural line, including both specified endpoint maps. -/
theorem read_nameLine (line : NamedLine A D) : readLine (nameLine line) = line := by
  apply line_ext
  · intro d point
    change D.restrict (line.value (A.restrict point CubeSub.weaken)) (substituteNewest (.literal 0 true)) = line.value point
    rw [← line.natural, D.compose, substituteNewest_lift_weaken, D.identity]
  · exact funext (SignatureNativeCodeLinePullbacks.nameLine_endpoint line)

theorem nameLine_substitute (line : NamedLine B D) (change : Map A B) :
    nameLine (line.substitute change) = (cylinderMap change).thenMap (nameLine line) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem readLine_reindex (line : Map (Cylinder B) D) (change : Map A B) :
    readLine ((cylinderMap change).thenMap line) = (readLine line).substitute change :=
  (congrArg (fun named => readLine ((cylinderMap change).thenMap named)) (name_readLine line).symm).trans
    ((congrArg readLine (nameLine_substitute (readLine line) change).symm).trans (read_nameLine _))

theorem classify_reindex (family : Model B) (change : Map A B) :
    (family.reindex change).classify = change.thenMap family.classify :=
  (congrArg (fun displayed => (displayed.reindex change).classify) (Russell.decodeFibrant_classify family).symm).trans
    ((congrArg Fibrant.classify (Russell.decodeFibrant_reindex family.classify change)).trans
      (Russell.classify_decodeFibrant _))

def signed {Γ : Context.{u}} (type : CodeIdentity Γ) (side : Bool) : Map Γ russellUniverse.{u} :=
  if side then type.next else type.first

def changeIdentity (type : CodeIdentity B) (change : Map A B) : CodeIdentity A :=
  ⟨change.thenMap type.first, change.thenMap type.next⟩

theorem changeIdentity_signed (type : CodeIdentity B) (change : Map A B) (side : Bool) :
    signed (changeIdentity type change) side = change.thenMap (signed type side) := by
  cases side <;> rfl

/-- A displayed code line over the actual cylinder with its two fixed
    endpoint families. The equalities include chosen Kan composition. -/
structure Realized (type : CodeIdentity B) where
  family : Model (Cylinder B)
  atEnd : ∀ side, family.reindex (endpointMap B side) = Russell.decodeFibrant (signed type side)

namespace Realized

variable {type : CodeIdentity B}

def fromProof (proof : LargePathAt type) : Realized type where
  family := lineFamily (SignatureLexical.largeLine type proof)
  atEnd side := SignatureNativeCodeLinePullbacks.lineFamily_endpoint (SignatureLexical.largeLine type proof) side

def line (model : Realized type) : NamedLine B russellUniverse.{u} := readLine model.family.classify

theorem line_signed (model : Realized type) (side : Bool) : model.line.endpoint side = signed type side :=
  (classify_reindex model.family (endpointMap B side)).symm.trans
    ((congrArg Fibrant.classify (model.atEnd side)).trans (Russell.classify_decodeFibrant _))

theorem line_fromProof (proof : LargePathAt type) :
    (fromProof proof).line = SignatureLexical.largeLine type proof :=
  (congrArg readLine (Russell.classify_decodeFibrant _)).trans (read_nameLine _)

theorem line_family (model : Realized type) : lineFamily model.line = model.family :=
  (congrArg Russell.decodeFibrant (name_readLine model.family.classify)).trans
    (Russell.decodeFibrant_classify model.family)

private theorem line_type (model : Realized type) : model.line.codeIdentity = type := by
  cases type with
  | mk first next =>
    exact (congrArg (fun code => CodeIdentity.mk code (model.line.endpoint true)) (model.line_signed false)).trans
      (congrArg (CodeIdentity.mk first) (model.line_signed true))

/-- Recover a typed identity proof from the actual small displayed line.
    The proof uses a canonical name for the original native cube. -/
def toProof (model : Realized type) : LargePathAt type :=
  model.line_type ▸ namedCodeProof model.line

private theorem cast_proof_reads {Γ : Context.{u}} {type : CodeIdentity Γ}
    (line : NamedLine Γ russellUniverse.{u}) (agree : line.codeIdentity = type) :
    SignatureLexical.largeLine type (agree ▸ namedCodeProof line) = line := by
  cases agree
  exact namedCodeProof_reads line

theorem toProof_line (model : Realized type) : SignatureLexical.largeLine type model.toProof = model.line :=
  cast_proof_reads model.line model.line_type

theorem ext {first next : Realized type} (same : first.family = next.family) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem fromProof_toProof (model : Realized type) : fromProof model.toProof = model :=
  ext ((congrArg lineFamily model.toProof_line).trans model.line_family)

/-- If two checked proofs read the same complete code line, their maps
    to the native two-endpoint proof object agree literally. -/
theorem proof_names {first next : LargePathAt type}
    (same : SignatureLexical.largeLine type first = SignatureLexical.largeLine type next) :
    first.term.name = next.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let old := first.term.name.apply point
  let new := next.term.name.apply point
  have base : old.1 = new.1 := (first.atParameter point).trans (next.atParameter point).symm
  have domain : old.2.value.1 = new.2.value.1 :=
    old.2.atLine.trans ((congrArg (fun parameter => B.restrict parameter CubeSub.weaken) base).trans new.2.atLine.symm)
  exact Sigma.ext base (PathLine.Member.heq_value base
    (Sigma.ext domain (heq_of_eq (congrArg (fun line => line.value point) same))))

theorem toProof_fromProof_name (proof : LargePathAt type) :
    (fromProof proof).toProof.term.name = proof.term.name :=
  proof_names (((fromProof proof).toProof_line).trans (line_fromProof proof))

/-- Reindex the actual displayed family along the external map, keeping
    its whole clock and the exact restricted endpoint displays. -/
def reindex (model : Realized type) (change : Map A B) : Realized (changeIdentity type change) where
  family := model.family.reindex (cylinderMap change)
  atEnd side :=
    ((model.family.reindex_compose (cylinderMap change) (endpointMap A side)).trans
      ((congrArg model.family.reindex (cylinder_endpoint change side)).trans
        (model.family.reindex_compose (endpointMap B side) change).symm)).trans
          ((congrArg (fun family => family.reindex change) (model.atEnd side)).trans
            ((Russell.decodeFibrant_reindex (signed type side) change).trans
              (congrArg Russell.decodeFibrant (changeIdentity_signed type change side).symm)))

theorem reindex_line (model : Realized type) (change : Map A B) :
    (model.reindex change).line = model.line.substitute change :=
  (congrArg readLine (classify_reindex model.family (cylinderMap change))).trans
    (readLine_reindex model.family.classify change)

theorem reindex_proof (model : Realized type) (change : Map A B) :
    SignatureLexical.largeLine (changeIdentity type change) (model.reindex change).toProof =
      (SignatureLexical.largeLine type model.toProof).substitute change :=
  ((model.reindex change).toProof_line.trans (model.reindex_line change)).trans
    (congrArg (fun line => NamedLine.substitute line change) model.toProof_line).symm

def field (model : Realized type) : IdentityField.{u} := ⟨B, model.line⟩

theorem reindex_field (model : Realized type) (change : Map A B) :
    (model.reindex change).field = model.field.pull change :=
  congrArg (IdentityField.mk A) (model.reindex_line change)

/-- The actual endpoint equivalence interpreted by the recovered source
    proof uses the original two checked endpoint codes. -/
def equivalence (model : Realized type) :
    RelativeEquivalence (Russell.decodeFibrant type.first) (Russell.decodeFibrant type.next) :=
  SignatureKaposiKovacsTerminalFields.codeEquivalence model.toProof

private theorem equivalence_congr {first next : NamedLine B russellUniverse.{u}} (same : first = next) :
    HEq (SignatureKaposiKovacsTerminalFields.equivalence first)
      (SignatureKaposiKovacsTerminalFields.equivalence next) := by
  cases same
  rfl

theorem equivalence_fromProof (proof : LargePathAt type) :
    (fromProof proof).equivalence = SignatureKaposiKovacsTerminalFields.codeEquivalence proof :=
  eq_of_heq (equivalence_congr (((fromProof proof).toProof_line).trans (line_fromProof proof)))

/-- The two exact family projections form a strict transport square
    and hence specify a coherent comparison in each exterior rank. -/
def projection (model : Realized type) (change : Map A B) :
    IdentityField.Square (model.reindex change).field model.field change :=
  cast (congrArg (fun line : NamedLine A russellUniverse.{u} =>
    IdentityField.Square ⟨A, line⟩ model.field change) (model.reindex_line change).symm)
      (model.field.projection change)

private theorem cast_keeps {U V : Type (u + 1)} (same : U = V) (value : U) :
    HEq (cast same value) value := by
  cases same
  rfl

theorem projection_exact (model : Realized type) (change : Map A B) :
    HEq (model.projection change) (model.field.projection change) :=
  cast_keeps _ _

def transportRoof (model : Realized type) :=
  SignatureNativeUniverseEquivalenceRoofs.transportRoof model.field

/-- Reindex a checked native proof by its actual displayed family. -/
def pullProof (proof : LargePathAt type) (change : Map A B) : LargePathAt (changeIdentity type change) :=
  ((fromProof proof).reindex change).toProof

theorem pullProof_line (proof : LargePathAt type) (change : Map A B) :
    SignatureLexical.largeLine (changeIdentity type change) (pullProof proof change) =
      (SignatureLexical.largeLine type proof).substitute change :=
  ((fromProof proof).reindex_proof change).trans
    (congrArg (fun line => line.substitute change) (((fromProof proof).toProof_line).trans (line_fromProof proof)))

theorem fromProof_pullProof (proof : LargePathAt type) (change : Map A B) :
    fromProof (pullProof proof change) = (fromProof proof).reindex change :=
  fromProof_toProof _

end Realized

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineGeometry
