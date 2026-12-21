import CubicalSignatureNativeCodeLineTransportSpans
import CubicalSignatureNativePrefixCodeLineModels
import CubicalSignatureMarkedRoofTargetChange
import CubicalSignatureGuardedHomotopyZigzags
import CubicalSignatureRankedSectionedRoofEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeFixedCodeLineTransport

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle Pullback)
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.Localization (includeMaps inverts)
open SignatureRankedSectionedRoofNerve (discrete)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves
open SignatureMarkedRoofTargetChange (post pull pullback pull_left pull_right sourceHomotopy targetHomotopy)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

/-- Whole native code lines at a fixed model, including both exact signed
    endpoint families and their chosen Kan operations. -/
structure Line where
  whole : Model (Cylinder A)
  atEnd : ∀ side, whole.reindex (endpointMap A side) = ends side

variable {ends} in
def Line.include (X : Line ends) (side : Bool) :
    FamilyMap (ends side).family.projection X.whole.family.projection (endpointMap A side) :=
  X.whole.family.realizedMap (endpointMap A side) (congrArg Fibrant.family (X.atEnd side))

variable {ends} in
theorem Line.include_injective (X : Line ends) (side : Bool) {d : Nat} :
    Function.Injective (@(X.include side).value.apply d) := by
  have lift := X.whole.family.realizedLift (endpointMap A side) (congrArg Fibrant.family (X.atEnd side))
  intro first next same
  apply lift.ext _ same
  exact (congrArg Prod.fst ((X.include side).over first)).symm.trans
    ((congrArg (fun point => point.1.1) same).trans (congrArg Prod.fst ((X.include side).over next)))

/-- A strict line comparison retains the actual signed inclusions. -/
structure Move (X Y : Line ends) where
  whole : Arrow X.whole Y.whole
  signed : ∀ side, (X.include side).value.thenMap whole.value = (Y.include side).value

namespace Move

theorem ext {X Y : Line ends} {first next : Move ends X Y} (same : first.whole = next.whole) : first = next := by
  cases first
  cases next
  cases same
  rfl

end Move

def category : SortCategory where
  Obj := Line ends
  Hom := Move ends
  id X := ⟨(SignatureNativeUniverseRoofs.category (Cylinder A)).id X.whole, fun _ => rfl⟩
  thenDo first next := ⟨first.whole.thenFamily next.whole, fun side =>
    (congrArg (fun map => map.thenMap next.whole.value) (first.signed side)).trans (next.signed side)⟩
  id_then f := Move.ext ends ((SignatureNativeUniverseRoofs.category (Cylinder A)).id_then f.whole)
  then_id f := Move.ext ends ((SignatureNativeUniverseRoofs.category (Cylinder A)).then_id f.whole)
  assoc f g h := Move.ext ends ((SignatureNativeUniverseRoofs.category (Cylinder A)).assoc f.whole g.whole h.whole)

/-- The transport of a signed line is a span of actual fibrant endpoint
    models with both legs uniformly marked. -/
structure EndpointSpan where
  apex : Model A
  leg : ∀ side, Arrow apex (ends side)
  cover : ∀ side, Marked (leg side)

structure SpanMove (first next : EndpointSpan ends) where
  value : Arrow first.apex next.apex
  commutes : ∀ side, value.thenFamily (next.leg side) = first.leg side

namespace SpanMove

theorem ext {X Y : EndpointSpan ends} {first next : SpanMove ends X Y} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

end SpanMove

def spans : SortCategory where
  Obj := EndpointSpan ends
  Hom := SpanMove ends
  id X := ⟨(SignatureNativeUniverseRoofs.category A).id X.apex, fun side =>
    (SignatureNativeUniverseRoofs.category A).id_then (X.leg side)⟩
  thenDo {_ _ Z} first next := ⟨first.value.thenFamily next.value, fun side =>
    ((SignatureNativeUniverseRoofs.category A).assoc first.value next.value (Z.leg side)).trans
      ((congrArg first.value.thenFamily (next.commutes side)).trans (first.commutes side))⟩
  id_then f := SpanMove.ext ends ((SignatureNativeUniverseRoofs.category A).id_then f.value)
  then_id f := SpanMove.ext ends ((SignatureNativeUniverseRoofs.category A).then_id f.value)
  assoc f g h := SpanMove.ext ends ((SignatureNativeUniverseRoofs.category A).assoc f.value g.value h.value)

private def castArrow {first next : Model A} (same : first = next) : Arrow first next := by
  cases same
  exact (SignatureNativeUniverseRoofs.category A).id _

private def castInverse {first next : Model A} (same : first = next) :
    Inverse (E := SignatureNativeUniverseRoofs.category A) (castArrow same) := by
  cases same
  exact ⟨_, (SignatureNativeUniverseRoofs.category A).id_then _, (SignatureNativeUniverseRoofs.category A).id_then _⟩

private abbrev atSide (X : Line ends) (side : Bool) :=
  (congrArg X.whole.reindex (clock_endpoint A side)).trans (X.atEnd side)

private theorem include_cast {whole : Model (Cylinder A)} {target : Model A}
    {first next : Map A (Cylinder A)} (same : first = next) (stored : whole.reindex next = target)
    {d : Nat} (point : (whole.reindex first).family.total.At d) :
    (whole.family.realizedMap next (congrArg Fibrant.family stored)).value.apply
        ((castArrow ((congrArg whole.reindex same).trans stored)).value.apply point) =
      (whole.family.reindexFamilyMap first).value.apply point := by
  cases same
  cases stored
  rfl

private theorem retag_include (X : Line ends) (side : Bool) {d : Nat}
    (point : ((clock A).endType X.whole side).family.total.At d) :
    (X.include side).value.apply ((castArrow (atSide ends X side)).value.apply point) =
      ((clock A).endInclude X.whole side).value.apply point :=
  include_cast (clock_endpoint A side) (X.atEnd side) point

def transportSpan (X : Line ends) : EndpointSpan ends where
  apex := SignatureNativeLinePathSpans.model (clock A) X.whole
  leg side := (SignatureNativeLinePathSpans.projection (clock A) X.whole side).thenFamily (castArrow (atSide ends X side))
  cover side := Marked.thenMap (SignatureNativeLinePathSpans.marked (clock A) X.whole side)
    (Marked.ofInverse (castInverse (atSide ends X side)))

/-- An endpoint leg reads the signed restriction of the named whole lift. -/
theorem include_trajectory (X : Line ends) (side : Bool) {d : Nat} (point : (transportSpan ends X).apex.family.total.At d) :
    (X.include side).value.apply (((transportSpan ends X).leg side).value.apply point) =
      X.whole.family.total.restrict ((SignatureNativeLinePathSpans.trajectory (clock A) X.whole).apply point)
        (BoundSides.CubeSub.close side) :=
  (retag_include ends X side _).trans (SignatureNativeLinePathSpans.atEnd_value (clock A) X.whole side point)

def transportMove {X Y : Line ends} (move : Move ends X Y) : SpanMove ends (transportSpan ends X) (transportSpan ends Y) where
  value := SignatureNativeLinePathSpans.map (clock A) move.whole
  commutes side := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    apply Line.include_injective Y side
    exact (retag_include ends Y side _).trans
      ((SignatureNativeLinePathSpans.map_endpoint_value (clock A) move.whole side point).trans
        ((congrArg move.whole.value.apply (retag_include ends X side _).symm).trans
          (congrArg (fun map => map.apply ((transportSpan ends X).leg side |>.value.apply point)) (move.signed side))))

/-- The entire actual clock span is functorial under the original
    refinements, without selecting a representative for transport. -/
def spansOf : Functor (category ends) (spans ends) where
  obj := transportSpan ends
  map := transportMove ends
  map_id X := SpanMove.ext ends (SignatureNativeLinePathSpans.map_id (clock A) X.whole)
  map_comp first next := SpanMove.ext ends (SignatureNativeLinePathSpans.map_then (clock A) first.whole next.whole)

abbrev Localized (A : Context.{u}) :=
  GuardedCarrierReflection.Localization.category (D := SignatureNativeUniverseRoofs.category A) Marked

private abbrev maps (A : Context.{u}) := includeMaps (D := SignatureNativeUniverseRoofs.category A) Marked

private abbrev legInverse (span : EndpointSpan ends) (side : Bool) :
    Inverse (E := Localized A) ((maps A).map (span.leg side)) :=
  inverts (D := SignatureNativeUniverseRoofs.category A) Marked (span.leg side) (span.cover side)

/-- The ordinary localized transport is the marked lower leg inverted
    and then the original marked upper leg. -/
def fraction (span : EndpointSpan ends) : (Localized A).Hom (ends false) (ends true) :=
  (Localized A).thenDo (legInverse ends span false).inv ((maps A).map (span.leg true))

def fractionInverse (span : EndpointSpan ends) : Inverse (fraction ends span) :=
  let lower := legInverse ends span false
  composeInverse ⟨(maps A).map (span.leg false), lower.inv_forward, lower.forward_inv⟩ (legInverse ends span true)

private theorem lower_fraction (span : EndpointSpan ends) :
    (Localized A).thenDo ((maps A).map (span.leg false)) (fraction ends span) = (maps A).map (span.leg true) :=
  ((Localized A).assoc _ _ _).symm.trans
    ((congrArg (fun arrow => (Localized A).thenDo arrow ((maps A).map (span.leg true)))
      (legInverse ends span false).forward_inv).trans ((Localized A).id_then _))

/-- A refinement of the full span fixes the represented transport. -/
theorem fraction_refines {first next : EndpointSpan ends} (move : SpanMove ends first next) :
    fraction ends first = fraction ends next := by
  let L := Localized A
  let Q := maps A
  have legs (side : Bool) : L.thenDo (Q.map move.value) (Q.map (next.leg side)) = Q.map (first.leg side) :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map (move.commutes side))
  have reroute : L.thenDo (Q.map move.value) (Q.map (next.leg true)) =
      L.thenDo (Q.map (first.leg false)) (fraction ends next) :=
    (congrArg (L.thenDo (Q.map move.value)) (lower_fraction ends next).symm).trans
      ((L.assoc _ _ _).symm.trans (congrArg (fun arrow => L.thenDo arrow (fraction ends next)) (legs false)))
  exact Inverse.cancel_left (legInverse ends first false) ((lower_fraction ends first).trans ((legs true).symm.trans reroute))

def transport (X : Line ends) : (Localized A).Hom (ends false) (ends true) := fraction ends (transportSpan ends X)

theorem transport_natural {X Y : Line ends} (move : Move ends X Y) : transport ends X = transport ends Y :=
  fraction_refines ends (transportMove ends move)

private abbrev Transports := (Localized A).Hom (ends false) (ends true)

private def detect : Functor (category ends) (discrete (Transports ends)) where
  obj := transport ends
  map f := ⟨transport_natural ends f⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Endpoint transport descends to a discrete invariant after any choice
    of marks on the fixed signed line category. -/
def localizedTransport (mark : ∀ {X Y : Line ends}, Move ends X Y → Prop) :
    Functor (GuardedCarrierReflection.Localization.category (D := category ends) mark) (discrete (Transports ends)) :=
  GuardedCarrierReflection.Localization.descend (D := category ends) mark (detect ends)
    (fun move _ => ⟨⟨((detect ends).map move).down.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)

/-- Two lines with different localized transport cannot both receive
    arrows from one object, even after localizing at all line arrows. -/
theorem no_weakly_initial (first next : Line ends) (different : transport ends first ≠ transport ends next)
    (mark : ∀ {X Y : Line ends}, Move ends X Y → Prop) :
    ¬ ∃ source : Line ends, ∀ target : Line ends,
      Nonempty ((GuardedCarrierReflection.Localization.category (D := category ends) mark).Hom source target) := by
  rintro ⟨source, arrows⟩
  obtain ⟨left⟩ := arrows first
  obtain ⟨right⟩ := arrows next
  let invariant := localizedTransport ends mark
  exact different (((invariant.map left).down).symm.trans ((invariant.map right).down))

section Roofs

variable (span : EndpointSpan ends) (source : Model A)

abbrev EndpointRoofs (source target : Model A) :=
  Cocycle.category (D := SignatureNativeUniverseRoofs.category A) Marked source target

private abbrev cover := SignatureNativeUniverseRoofs.hypercovers A

private abbrev push (side : Bool) := post (C := SignatureNativeUniverseRoofs.category A) Marked source (span.leg side)

private abbrev restore (side : Bool) := pull (C := SignatureNativeUniverseRoofs.category A) Marked (cover (A := A))
  (span.leg side) (span.cover side) source

/-- Change the target of an actual roof by pulling back along the lower
    marked endpoint and postcomposing with the upper endpoint. -/
def forwardRoofs : Functor (EndpointRoofs source (ends false)) (EndpointRoofs source (ends true)) :=
  (restore ends span source false).comp (push ends span source true)

def backwardRoofs : Functor (EndpointRoofs source (ends true)) (EndpointRoofs source (ends false)) :=
  (restore ends span source true).comp (push ends span source false)

/-- The signed transport is inverse in every ordinary roof simplex,
    by two strict transformations with the literal chosen pullbacks. -/
theorem forward_backward : SimplicialZigzag
    ((forwardRoofs ends span source).comp (backwardRoofs ends span source))
    (Nerve.identity (EndpointRoofs source (ends false))) := by
  let hi := sourceHomotopy (C := SignatureNativeUniverseRoofs.category A) Marked (cover (A := A))
    (span.leg true) (span.cover true) source
  let lo := targetHomotopy (C := SignatureNativeUniverseRoofs.category A) Marked (cover (A := A))
    (span.leg false) (span.cover false) source
  exact .trans (((SimplicialZigzag.reverse (.step hi)).whiskerBefore (restore ends span source false)).whiskerAfter
    (push ends span source false)) (.step lo)

theorem backward_forward : SimplicialZigzag
    ((backwardRoofs ends span source).comp (forwardRoofs ends span source))
    (Nerve.identity (EndpointRoofs source (ends true))) := by
  let lo := sourceHomotopy (C := SignatureNativeUniverseRoofs.category A) Marked (cover (A := A))
    (span.leg false) (span.cover false) source
  let hi := targetHomotopy (C := SignatureNativeUniverseRoofs.category A) Marked (cover (A := A))
    (span.leg true) (span.cover true) source
  exact .trans (((SimplicialZigzag.reverse (.step lo)).whiskerBefore (restore ends span source true)).whiskerAfter
    (push ends span source true)) (.step hi)

end Roofs

section Refinements

private abbrev Native := SignatureNativeUniverseRoofs.category A

private theorem jointlyMonic {U V T C : Model A} {f : Arrow U T} {g : Arrow V T} (cone : Pullback (D := Native (A := A)) f g)
    {a b : Arrow C cone.apex} (left : a.thenFamily cone.left = b.thenFamily cone.left)
    (right : a.thenFamily cone.right = b.thenFamily cone.right) : a = b := by
  let D := Native (A := A)
  have square : D.thenDo (a.thenFamily cone.left) f = D.thenDo (a.thenFamily cone.right) g :=
    (D.assoc _ _ _).trans ((congrArg (D.thenDo a) cone.square).trans (D.assoc _ _ _).symm)
  exact (cone.unique _ _ square a rfl rfl).trans (cone.unique _ _ square b left.symm right.symm).symm

variable {first next : EndpointSpan ends} (move : SpanMove ends first next) {source : Model A}

private abbrev lowerCone (span : EndpointSpan ends) (roof : Cocycle (D := Native (A := A)) Marked source (ends false)) :=
  pullback (C := Native (A := A)) Marked (cover (A := A)) (span.leg false) (span.cover false) roof

private theorem bridgeSquare (roof : Cocycle (D := Native (A := A)) Marked source (ends false)) :
    (lowerCone ends first roof).left.thenFamily roof.right =
      ((lowerCone ends first roof).right.thenFamily move.value).thenFamily (next.leg false) :=
  (lowerCone ends first roof).square.trans
    ((congrArg (lowerCone ends first roof).right.thenFamily (move.commutes false).symm).trans
      ((Native (A := A)).assoc _ _ _).symm)

private def bridge (roof : Cocycle (D := Native (A := A)) Marked source (ends false)) :
    Arrow (lowerCone ends first roof).apex (lowerCone ends next roof).apex :=
  (lowerCone ends next roof).lift (lowerCone ends first roof).left
    ((lowerCone ends first roof).right.thenFamily move.value) (bridgeSquare ends move roof)

private theorem bridge_left (roof : Cocycle (D := Native (A := A)) Marked source (ends false)) :
    (bridge ends move roof).thenFamily (lowerCone ends next roof).left = (lowerCone ends first roof).left :=
  (lowerCone ends next roof).lift_left _ _ (bridgeSquare ends move roof)

private theorem bridge_right (roof : Cocycle (D := Native (A := A)) Marked source (ends false)) :
    (bridge ends move roof).thenFamily (lowerCone ends next roof).right = (lowerCone ends first roof).right.thenFamily move.value :=
  (lowerCone ends next roof).lift_right _ _ (bridgeSquare ends move roof)

/-- Refining the endpoint span acts by the actual comparison of the
    lower pullbacks, retaining both triangles of every upper roof. -/
def forwardRefinement : Transformation (forwardRoofs ends first source) (forwardRoofs ends next source) where
  component roof := by
    let D := Native (A := A)
    refine ⟨bridge ends move roof, ?_, ?_⟩
    · exact (D.assoc _ _ _).symm.trans (congrArg (fun f => D.thenDo f roof.left) (bridge_left ends move roof))
    · exact (D.assoc _ _ _).symm.trans
        ((congrArg (fun f => D.thenDo f (next.leg true)) (bridge_right ends move roof)).trans
          ((D.assoc _ _ _).trans (congrArg (D.thenDo (lowerCone ends first roof).right) (move.commutes true))))
  natural {R T} arrow := by
    let D := Native (A := A)
    let firstMap := ((restore ends first source false).map arrow).value
    let nextMap := ((restore ends next source false).map arrow).value
    let hR := bridge ends move R
    let hT := bridge ends move T
    let P := lowerCone ends first T
    let Q := lowerCone ends next T
    apply Cocycle.Refinement.ext (D := D) Marked
    change D.thenDo firstMap hT = D.thenDo hR nextMap
    apply jointlyMonic Q
    · exact (D.assoc _ _ _).trans
        ((congrArg (D.thenDo firstMap) (bridge_left ends move T)).trans
          ((pull_left (C := D) Marked (cover (A := A)) (first.leg false) (first.cover false) arrow).trans
            (((congrArg (fun f => D.thenDo f arrow.value) (bridge_left ends move R).symm).trans
              ((D.assoc _ _ _).trans (congrArg (D.thenDo hR)
                (pull_left (C := D) Marked (cover (A := A)) (next.leg false) (next.cover false) arrow).symm))).trans
              (D.assoc _ _ _).symm)))
    · exact (D.assoc _ _ _).trans
        ((congrArg (D.thenDo firstMap) (bridge_right ends move T)).trans
          ((D.assoc _ _ _).symm.trans
            ((congrArg (fun f => D.thenDo f move.value)
              (pull_right (C := D) Marked (cover (A := A)) (first.leg false) (first.cover false) arrow)).trans
              ((bridge_right ends move R).symm.trans
                ((congrArg (D.thenDo hR)
                  (pull_right (C := D) Marked (cover (A := A)) (next.leg false) (next.cover false) arrow).symm).trans
                  (D.assoc _ _ _).symm)))))

/-- The forward roof actions of the two spans agree up to homotopy in
    every degree, by the explicit refinement of chosen pullbacks. -/
def forwardRefinementHomotopy : Nerve.SimplicialHomotopy (forwardRoofs ends first source) (forwardRoofs ends next source) :=
  Nerve.transformationHomotopy (forwardRefinement ends move)

end Refinements

end
end NatCubical.Glue.Sections.SignatureNativeFixedCodeLineTransport
