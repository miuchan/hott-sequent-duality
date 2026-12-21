import CubicalSignatureNativeWrittenMatchingProofGraph
import CubicalSignatureNativePrefixArityLimits

namespace NatCubical.Glue.Sections.SignatureNativeMemberProofMatchingGraph

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape external)
open SignatureNativePrefixArityLimits (product)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap matchingTarget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (pullbackKan)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (S : Shape P.paths) (Q : Context.{u})

private def parts : ULift.{u} Bool → Shape P.paths
  | ⟨false⟩ => S
  | ⟨true⟩ => external P.paths Q

/-- The original arity with one independent whole-proof coordinate. -/
abbrev arity : Shape P.paths := product (parts S Q)

private abbrev oldSlot : ULift.{u} Bool := ⟨false⟩
private abbrev proofSlot : ULift.{u} Bool := ⟨true⟩

private def label {X : P.models.Obj} {d : Nat} (point : (S.space X).At d) (proof : Q.At d) :
    ((arity S Q).space X).At d
  | ⟨false⟩ => point
  | ⟨true⟩ => proof

private theorem label_ext {X : P.models.Obj} {d : Nat} {first last : ((arity S Q).space X).At d}
    (old : first oldSlot = last oldSlot) (proof : first proofSlot = last proofSlot) : first = last :=
  funext fun
    | ⟨false⟩ => old
    | ⟨true⟩ => proof

section Display

variable {S Q} {X : Model S} (read : Map X.total Q)

/-- Retain both the actual earlier argument and the complete proof of
    the original member. -/
def name : Map X.total ((arity S Q).space X.old) where
  apply point := label S Q point.1 (read.apply point)
  natural point sub := label_ext S Q rfl (read.natural point sub)

private abbrev Fibre {d : Nat} (point : ((arity S Q).space X.old).At d) :=
  {member : X.family.family.fibre (point oldSlot) // read.apply ⟨point oldSlot, member⟩ = point proofSlot}

private theorem fibre_ext {d : Nat} {first last : ((arity S Q).space X.old).At d} (same : first = last)
    {a : Fibre read first} {b : Fibre read last} (member : HEq a.val b.val) : HEq a b := by
  cases same
  exact heq_of_eq (Subtype.ext (eq_of_heq member))

/-- Each new fibre is the small subtype of the original members with
    exactly the named whole proof. No original member is discarded. -/
def displayed : Displayed.{u+1,u} ((arity S Q).space X.old) where
  fibre := Fibre read
  restrict {_ _ p} value sub :=
    ⟨X.family.family.restrict value.val sub,
      ((read.natural ⟨p oldSlot, value.val⟩ sub).symm).trans
        (congrArg (fun proof => Q.restrict proof sub) value.property)⟩
  identity member := fibre_ext read (((arity S Q).space X.old).identity _) (X.family.family.identity member.val)
  compose member first next :=
    fibre_ext read (((arity S Q).space X.old).compose _ first next) (X.family.family.compose member.val first next)
  congruent {_ _ p} member _ _ same :=
    fibre_ext read (((arity S Q).space X.old).congruent p same) (X.family.family.congruent member.val same)

def decode : Map (displayed read).total X.total :=
  ⟨fun point => ⟨point.1 oldSlot, point.2.val⟩, fun _ _ => rfl⟩

def encode : Map X.total (displayed read).total where
  apply point := ⟨(name read).apply point, ⟨point.2, rfl⟩⟩
  natural point sub := Sigma.ext ((name read).natural point sub)
    (fibre_ext read ((name read).natural point sub) HEq.rfl)

theorem decode_label {d : Nat} (point : (displayed read).total.At d) :
    read.apply ((decode read).apply point) = point.1 proofSlot :=
  point.2.property

/-- Read the independently named whole proof of the retained member. -/
def proofProjection : Map (displayed read).total Q :=
  ⟨fun point => point.1 proofSlot, fun _ _ => rfl⟩

theorem decode_proof : (decode read).thenMap read = proofProjection read :=
  Map.equal_of_apply_eq fun point => decode_label read point

/-- Retain the original member and its uniquely determined whole proof,
    with literal inverses on all generalized cubes. -/
def totalIso : Iso (displayed read).total X.total where
  forward := decode read
  backward := encode read
  backward_forward point :=
    have same : (name read).apply ((decode read).apply point) = point.1 :=
      label_ext S Q rfl (decode_label read point)
    Sigma.ext same (fibre_ext read same HEq.rfl)
  forward_backward _ := rfl

theorem totalIso_over : (decode read).thenMap (name read) = (displayed read).projection :=
  Map.equal_of_apply_eq fun point => label_ext S Q rfl (decode_label read point)

/-- The joint earlier argument and whole-proof projection supplies the
    chosen Kan operation on the enlarged arity. -/
def model (joint : Kan Cofibrations.original (name read)) : Model (arity S Q) :=
  ⟨X.old, ⟨displayed read, totalIso_over read ▸ (totalIso read).symm.moveKan (name read) joint⟩⟩

end Display

section Comparison

variable {S Q} {X Y : Model S} (f : Arrow X Y)
  (first : Map X.total Q) (last : Map Y.total Q)
  (agrees : f.value.value.thenMap last = first)
  (firstKan : Kan Cofibrations.original (name first)) (lastKan : Kan Cofibrations.original (name last))

/-- Write the original member map in the enlarged displayed family.
    The proof coordinate is preserved by the actual strict read law. -/
def write : Arrow (model first firstKan) (model last lastKan) where
  old := f.old
  value := ⟨((decode first).thenMap f.value.value).thenMap (encode last), fun point =>
    label_ext S Q (f.value.over ((decode first).apply point))
      ((congrArg (fun m => m.apply ((decode first).apply point)) agrees).trans (decode_label first point))⟩

theorem write_member :
    (write f first last agrees firstKan lastKan).value.value.thenMap (decode last) =
      (decode first).thenMap f.value.value :=
  rfl

theorem write_proof {d : Nat} (point : (displayed first).total.At d) :
    (((write f first last agrees firstKan lastKan).value.value.apply point).1 proofSlot) = point.1 proofSlot :=
  congrArg (fun p => p proofSlot) ((write f first last agrees firstKan lastKan).value.over point)

theorem write_whole :
    (write f first last agrees firstKan lastKan).value.value.thenMap (proofProjection last) = proofProjection first :=
  Map.equal_of_apply_eq (write_proof f first last agrees firstKan lastKan)

private abbrev NamedRequest := ((arity S Q).change f.old).pullback (displayed last).projection

private def toNames : Map (matchingTarget f) (NamedRequest f last) where
  apply point :=
    ⟨((encode last).apply point.val.1, label S Q point.val.2 (last.apply point.val.1)),
      label_ext S Q point.property rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((encode last).natural point.val.1 sub)
    (label_ext S Q rfl (last.natural point.val.1 sub)))

private def fromNames : Map (NamedRequest f last) (matchingTarget f) where
  apply point := ⟨((decode last).apply point.val.1, point.val.2 oldSlot),
    congrArg (fun p => p oldSlot) point.property⟩
  natural _ _ := rfl

/-- Every original matching request has exactly the enriched name whose
    source proof coordinate is the actual target member's whole proof. -/
def requestIso : Iso (matchingTarget f) (NamedRequest f last) where
  forward := toNames f last
  backward := fromNames f last
  backward_forward _ := rfl
  forward_backward point :=
    Subtype.ext (Prod.ext ((totalIso last).backward_forward point.val.1)
      (label_ext S Q rfl ((decode_label last point.val.1).trans
        (congrArg (fun p => p proofSlot) point.property).symm)))

/-- The graph comparison uses exactly the same request exchange. -/
abbrev matchingIso : Iso (matchingTarget f) (matchingTarget (write f first last agrees firstKan lastKan)) :=
  requestIso f last

private abbrev change := (arity S Q).change f.old
private abbrev graphProjection := (displayed last).projection

private def swapRequest : Iso (NamedRequest f last) ((graphProjection last).pullback (change (Q := Q) f)) where
  forward := ⟨fun request => ⟨(request.val.2, request.val.1), request.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun request => ⟨(request.val.2, request.val.1), request.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private abbrev requestArgument :=
  (requestIso f last).forward.thenMap ((change (Q := Q) f).pullbackForget (graphProjection last))

/-- A relative Kan comparison into a fibrant named graph constructs
    the source's joint Kan operation. The source need not come with
    a second fibrancy certificate for the new proof coordinate. -/
def sourceKan (relative : Kan Cofibrations.original (matchingMap f)) :
    Kan Cofibrations.original (name first) := by
  have changed : Kan Cofibrations.original (requestArgument f last) :=
    (requestIso f last).symm.moveKan _
      ((swapRequest f last).readKan _
        (pullbackKan (graphProjection last) (change (Q := Q) f) (model last lastKan).family.kan))
  have exactName : (matchingMap f).thenMap (requestArgument f last) = name first :=
    Map.equal_of_apply_eq fun point => label_ext S Q rfl (congrArg (fun m => m.apply point) agrees)
  exact exactName ▸ DependentSum.composedKan changed relative

theorem matching_reads :
    (matchingMap (write f first last agrees firstKan lastKan)).thenMap
      (matchingIso f first last agrees firstKan lastKan).backward =
      (decode first).thenMap (matchingMap f) :=
  rfl

private abbrev names := matchingIso f first last agrees firstKan lastKan

/-- Move the original relative fillers along the exact matching chart. -/
def matchingUniform (original : UniformFillers (over := matchingMap f) Cofibrations.original) :
    UniformFillers (over := matchingMap (write f first last agrees firstKan lastKan)) Cofibrations.original :=
  UniformFillers.retract (larger := matchingMap f)
    { intoDomain := decode first
      backDomain := encode first
      intoBase := (names f first last agrees firstKan lastKan).backward
      backBase := (names f first last agrees firstKan lastKan).forward
      intoSquare _ := rfl
      backSquare point := ((names f first last agrees firstKan lastKan).forward_backward
        ((matchingMap (write f first last agrees firstKan lastKan)).apply ((encode first).apply point))).symm
      domainCancel := (totalIso first).backward_forward
      baseCancel := (names f first last agrees firstKan lastKan).forward_backward }
    original

/-- Read back the original relative fillers with the same old requests. -/
def originalUniform
    (observed : UniformFillers (over := matchingMap (write f first last agrees firstKan lastKan)) Cofibrations.original) :
    UniformFillers (over := matchingMap f) Cofibrations.original :=
  UniformFillers.retract (larger := matchingMap (write f first last agrees firstKan lastKan))
    { intoDomain := encode first
      backDomain := decode first
      intoBase := (names f first last agrees firstKan lastKan).forward
      backBase := (names f first last agrees firstKan lastKan).backward
      intoSquare point := ((names f first last agrees firstKan lastKan).forward_backward
        ((matchingMap (write f first last agrees firstKan lastKan)).apply ((encode first).apply point))).symm
      backSquare _ := rfl
      domainCancel := (totalIso first).forward_backward
      baseCancel := (names f first last agrees firstKan lastKan).backward_forward }
    observed

/-- Preserve and reflect the actual original mark without a thinness
    assumption on either native family. -/
theorem marked_iff :
    (P.adjoinUniverse (arity S Q)).Marked (write f first last agrees firstKan lastKan) ↔
      (P.adjoinUniverse S).Marked f :=
  ⟨fun h => ⟨h.1, h.2.elim fun uniform => ⟨originalUniform f first last agrees firstKan lastKan uniform⟩⟩,
    fun h => ⟨h.1, h.2.elim fun uniform => ⟨matchingUniform f first last agrees firstKan lastKan uniform⟩⟩⟩

end Comparison

section Checked

open BrownMappingPaths (paths)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureNativeAnchoredJCheckedRequests (Written Checked)
open SignatureNativeAnchoredJRequestReplay (Replayed)
open SignatureNativeComposedMatchingProofMotion (checkedWhole checkedWhole_replays)

variable {S} {X Y : Model S} (f : Arrow X Y)
  {source target : Host.{u}} {earlier later : Scope.{u}} (move : ScopeChange earlier later)
  {written : Written} (before : Checked source earlier written)
  (replayed : Replayed (target := target) move before)
  (input : Map X.total later.total) (output : Map Y.total earlier.total)

abbrev sourceProof : Map X.total (paths russellUniverse.{u}) :=
  input.thenMap (checkedWhole replayed.checked.call)

abbrev targetProof : Map Y.total (paths russellUniverse.{u}) :=
  output.thenMap (checkedWhole before.call)

variable (lexical : input.thenMap move.rename.change = f.value.value.thenMap output)

include lexical in
/-- The accepted written replay supplies preservation of the entire
    proof under the actual native lexical square. -/
theorem checked_preserves :
    f.value.value.thenMap (targetProof before output) = sourceProof move before replayed input :=
  (congrArg (fun m => m.thenMap (checkedWhole before.call)) lexical.symm).trans
    (congrArg input.thenMap (checkedWhole_replays move before replayed).symm)

variable (marked : (P.adjoinUniverse S).Marked f)
  (targetKan : Kan Cofibrations.original (name (targetProof before output)))

/-- The original mark and the actual target proof display generate the
    source's member-retaining display, using the checked lexical read. -/
def runtimeSource : Model (arity S (paths russellUniverse.{u})) :=
  model (sourceProof move before replayed input)
    (sourceKan f _ _ (checked_preserves f move before replayed input output lexical)
      targetKan (Classical.choice marked.2).kan)

/-- The runtime arrow retains all original members, with its additional
    proof coordinate determined by the actual checked operand. -/
def runtime :
    Arrow (runtimeSource f move before replayed input output lexical marked targetKan)
      (model (targetProof before output) targetKan) :=
  write f _ _ (checked_preserves f move before replayed input output lexical) _ targetKan

theorem runtime_marked :
    (P.adjoinUniverse (arity S (paths russellUniverse.{u}))).Marked
      (runtime f move before replayed input output lexical marked targetKan) :=
  (marked_iff f _ _ (checked_preserves f move before replayed input output lexical) _ targetKan).mpr marked

theorem runtime_member :
    (runtime f move before replayed input output lexical marked targetKan).value.value.thenMap
      (decode (targetProof before output)) =
      (decode (sourceProof move before replayed input)).thenMap f.value.value :=
  rfl

theorem runtime_whole :
    (runtime f move before replayed input output lexical marked targetKan).value.value.thenMap
      (proofProjection (targetProof before output)) =
      proofProjection (sourceProof move before replayed input) :=
  write_whole f _ _ (checked_preserves f move before replayed input output lexical) _ targetKan

section Encoded

variable {Q} (readback : Map Q (paths russellUniverse.{u}))
  (sourceLabel : Map X.total Q) (targetLabel : Map Y.total Q)
  (sourceExact : sourceLabel.thenMap readback = sourceProof move before replayed input)
  (targetExact : targetLabel.thenMap readback = targetProof before output)

include sourceExact targetExact lexical in
/-- A permitted proof coordinate can be a smaller cubical presheaf
    with faithful whole-proof readback. No fill against unnamed
    Russell paths is used to infer the encoded comparison. -/
theorem encoded_preserves
    (faithful : ∀ {d}, Function.Injective (@readback.apply d)) :
    f.value.value.thenMap targetLabel = sourceLabel :=
  Map.equal_of_apply_eq fun point => faithful
    (congrArg (fun m => m.apply point)
      ((congrArg f.value.value.thenMap targetExact).trans
        ((checked_preserves f move before replayed input output lexical).trans sourceExact.symm)))

variable (faithful : ∀ {d}, Function.Injective (@readback.apply d))
  (targetJoint : Kan Cofibrations.original (name targetLabel))

private abbrev encodedSourceKan :=
  sourceKan f sourceLabel targetLabel
    (encoded_preserves f move before replayed input output lexical readback
      sourceLabel targetLabel sourceExact targetExact (@faithful)) targetJoint (Classical.choice marked.2).kan

/-- Generate the actual native comparison on permissible proof names
    from the checked replay and the original marked arrow. -/
def encodedRuntime : Arrow (model sourceLabel
    (encodedSourceKan f move before replayed input output lexical marked readback sourceLabel
      targetLabel sourceExact targetExact (@faithful) targetJoint)) (model targetLabel targetJoint) :=
  write f sourceLabel targetLabel
    (encoded_preserves f move before replayed input output lexical readback
      sourceLabel targetLabel sourceExact targetExact (@faithful)) _ targetJoint

theorem encodedRuntime_marked :
    (P.adjoinUniverse (arity S Q)).Marked
      (encodedRuntime f move before replayed input output lexical marked readback sourceLabel
        targetLabel sourceExact targetExact (@faithful) targetJoint) :=
  (marked_iff f sourceLabel targetLabel
    (encoded_preserves f move before replayed input output lexical readback
      sourceLabel targetLabel sourceExact targetExact (@faithful)) _ targetJoint).mpr marked

theorem encodedRuntime_whole :
    ((encodedRuntime f move before replayed input output lexical marked readback sourceLabel
      targetLabel sourceExact targetExact (@faithful) targetJoint).value.value.thenMap (proofProjection targetLabel)).thenMap readback =
      (decode sourceLabel).thenMap (sourceProof move before replayed input) :=
  let holds := write_whole f sourceLabel targetLabel
    (encoded_preserves f move before replayed input output lexical readback
      sourceLabel targetLabel sourceExact targetExact (@faithful))
    (encodedSourceKan f move before replayed input output lexical marked readback sourceLabel
      targetLabel sourceExact targetExact (@faithful) targetJoint) targetJoint
  (congrArg (fun m : Map (displayed sourceLabel).total Q => m.thenMap readback) holds).trans
    ((congrArg (fun m => m.thenMap readback) (decode_proof sourceLabel).symm).trans
      (congrArg (decode sourceLabel).thenMap sourceExact))

end Encoded

end Checked

end
end NatCubical.Glue.Sections.SignatureNativeMemberProofMatchingGraph
