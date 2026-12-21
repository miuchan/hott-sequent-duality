import CubicalSignatureNativePrefixMemberIdentitySemantics
import CubicalSignatureNativePrefixEndpointPathNames
import CubicalSignatureRepresentableSeedCubes

namespace NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentityPathNames

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixMemberIdentitySemantics (presentation relative parameter whole)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths endpoint applyPaths constant)
open SignatureNativeArityMotionPaths (exchange pathMotion constant_motion)
open SquareAxes (swapFresh swap_close swap_close_lift)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

section PointNaming

variable {E I : Shape P} (over : Morphism E I) {X Y : C.Obj} (f : C.Hom X Y)

structure Probe (d : Nat) where
  base : (I.space (P f).apex).At d
  cap : (E.space X).At d
  full : (E.space Y).At (d+1)
  cap_over : (over.map X).apply cap = (I.change (P f).left).apply base
  full_over : (over.map Y).apply full = (I.motion f).apply base
  starts : (E.space Y).restrict full (CubeSub.close false) = (E.change f).apply cap

/-- Pointwise form of whole-path naming. Cubical naturality follows
    from uniqueness and the actual observations, without new choices. -/
structure PointNaming where
  value : ∀ {X Y} (f : C.Hom X Y) {d : Nat}, Probe over f d → (E.space (P f).apex).At d
  atBase : ∀ {X Y} (f : C.Hom X Y) {d : Nat} (p : Probe over f d),
    (over.map (P f).apex).apply (value f p) = p.base
  atCap : ∀ {X Y} (f : C.Hom X Y) {d : Nat} (p : Probe over f d),
    (E.change (P f).left).apply (value f p) = p.cap
  atFull : ∀ {X Y} (f : C.Hom X Y) {d : Nat} (p : Probe over f d),
    (E.motion f).apply (value f p) = p.full
  ext : ∀ {X Y} (f : C.Hom X Y) {d : Nat} {first next : (E.space (P f).apex).At d},
    (over.map (P f).apex).apply first = (over.map (P f).apex).apply next →
    (E.change (P f).left).apply first = (E.change (P f).left).apply next →
    (E.motion f).apply first = (E.motion f).apply next → first = next

end PointNaming

section FromNaming

open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)

variable {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (names : Naming entry motion)
  {X Y : C.Obj} (f : C.Hom X Y)

private def yoneda {G : Context.{u}} {d : Nat} (point : G.At d) : Map (cubeParameters.{u+1} d) G where
  apply cube := (NatCubical.Glue.Sections.nameMap point).apply cube.down
  natural cube sub := (NatCubical.Glue.Sections.nameMap point).natural cube.down sub

private theorem yoneda_then {G H : Context.{u}} {d : Nat} (point : G.At d) (move : Map G H) :
    (yoneda point).thenMap move = yoneda (move.apply point) := by
  apply Map.equal_of_apply_eq
  intro e cube
  rcases cube with ⟨cube⟩
  induction cube using Quot.ind with
  | mk sub => exact (move.natural point sub).symm

private theorem yoneda_generic {G : Context.{u}} {d : Nat} (point : G.At d) :
    (yoneda point).apply ⟨genericCube d⟩ = point :=
  nameMap_generic point

private def namedProbe {d : Nat} (p : Probe (projection entry motion) f d) :
    Request entry f (cubeParameters.{u+1} d) where
  base := yoneda p.base
  cap := yoneda p.cap
  full := yoneda (G := paths (entry.family Y).family.total) p.full
  cap_over := (yoneda_then p.cap _).trans ((congrArg yoneda p.cap_over).trans (yoneda_then p.base _).symm)
  full_over := (yoneda_then (G := paths (entry.family Y).family.total) p.full _).trans
    ((congrArg (yoneda (G := paths (D.space Y))) p.full_over).trans (yoneda_then p.base _).symm)
  starts := (yoneda_then (G := paths (entry.family Y).family.total) p.full _).trans
    ((congrArg yoneda p.starts).trans (yoneda_then p.cap _).symm)

def PointNaming.ofNaming : PointNaming (projection entry motion) where
  value {_ _} f {d} p := (names.value f (namedProbe f p)).apply ⟨genericCube d⟩
  atBase {_ _} f {d} p :=
    (congrArg (fun move => move.apply ⟨genericCube d⟩) (names.atBase f (namedProbe f p))).trans (yoneda_generic p.base)
  atCap {_ _} f {d} p :=
    (congrArg (fun move => move.apply ⟨genericCube d⟩) (names.atCap f (namedProbe f p))).trans (yoneda_generic p.cap)
  atFull {_ Y} f {d} p :=
    (congrArg (fun move => move.apply ⟨genericCube d⟩) (names.atFull f (namedProbe f p))).trans
      (yoneda_generic (G := paths (entry.family Y).family.total) (d := d) p.full)
  ext {_ _} f {_ _ _} atBase atCap atFull := names.ext f atBase atCap atFull

end FromNaming

section ToNaming

variable {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (names : PointNaming (projection entry motion)) {X Y : C.Obj} (f : C.Hom X Y)
  {A : Context.{u}} (request : Request entry f A)

private def atProbe {d : Nat} (point : A.At d) : Probe (projection entry motion) f d where
  base := request.base.apply point
  cap := request.cap.apply point
  full := request.full.apply point
  cap_over := congrArg (fun move => move.apply point) request.cap_over
  full_over := congrArg (fun (move : Map A (paths (D.space Y))) => move.apply point) request.full_over
  starts := congrArg (fun move => move.apply point) request.starts

private def namedMap : Map A (entry.family (P f).apex).family.total where
  apply point := names.value f (atProbe (motion := motion) f request point)
  natural point sub := by
    let previous := atProbe (motion := motion) f request point
    let next := atProbe (motion := motion) f request (A.restrict point sub)
    let value := names.value f previous
    apply names.ext f
    · exact (((entry.family (P f).apex).family.projection.natural value sub).symm.trans
        (congrArg (fun base => (D.space (P f).apex).restrict base sub) (names.atBase f previous))).trans
        ((request.base.natural point sub).trans (names.atBase f next).symm)
    · exact (((entry.change (P f).left).value.natural value sub).symm.trans
        (congrArg (fun cap => (entry.family X).family.total.restrict cap sub) (names.atCap f previous))).trans
        ((request.cap.natural point sub).trans (names.atCap f next).symm)
    · exact (((motion.value f).natural value sub).symm.trans
        (congrArg (fun full => (entry.family Y).family.total.restrict full sub.lift) (names.atFull f previous))).trans
        ((request.full.natural point sub).trans (names.atFull f next).symm)

def PointNaming.toNaming : Naming entry motion where
  value {_ _} f {_} request := namedMap names f request
  atBase {_ _} f {_} request := Map.equal_of_apply_eq fun point => names.atBase f (atProbe (motion := motion) f request point)
  atCap {_ _} f {_} request := Map.equal_of_apply_eq fun point => names.atCap f (atProbe (motion := motion) f request point)
  atFull {_ _} f {_} request := Map.equal_of_apply_eq fun point => names.atFull f (atProbe (motion := motion) f request point)
  ext {_ _} f := names.ext f

end ToNaming

section Identity

open SignatureNativePrefixIdentityInputs (identityArity read write)
open SignatureNativePrefixArityLimits (pathShape constantMorphism)

variable {S E I : Shape P} (over : Morphism E I) (index : Morphism S I)
  (ends : Bool → Morphism S E) (typed : ∀ side, (ends side).thenMap over = index)

abbrev identityParameter := SignatureNativePrefixIdentityInputs.parameter over index ends

variable (names : PointNaming over) {X Y : C.Obj} (f : C.Hom X Y) {d : Nat}
  (p : Probe (identityParameter over index ends) f d)

private abbrev cap := read over index ends p.cap
private abbrev target := read over index ends p.full

private theorem doubleSwap {A : Context.{u}} {d : Nat} (point : A.At ((d+1)+1)) :
    (exchange A).apply ((exchange A).apply point) = point := by
  have order : (swapFresh d).thenDo (swapFresh d) = CubeSub.identity := by
    funext coordinate
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) coordinate
  exact (A.compose point (swapFresh d) (swapFresh d)).trans
    ((congrArg (A.restrict point) order).trans (A.identity point))

private def prepared : Probe over f (d+1) where
  base := (I.space (P f).apex).restrict ((index.map (P f).apex).apply p.base) CubeSub.weaken
  cap := (cap over index ends f p).line
  full := (exchange (E.space Y)).apply (target over index ends f p).line
  cap_over := by
    let capPoint := cap over index ends f p
    have observed : capPoint.parameter = (S.change (P f).left).apply p.base := p.cap_over
    exact capPoint.projects.trans
      ((congrArg (fun point => (I.space X).restrict ((index.map X).apply point) CubeSub.weaken) observed).trans
        ((congrArg (fun point => (I.space X).restrict point CubeSub.weaken)
          (congrArg (fun move => move.apply p.base) (index.natural (P f).left)).symm).trans
          ((I.change (P f).left).natural _ CubeSub.weaken)))
  full_over := by
    let fullPoint := target over index ends f p
    have observed : fullPoint.parameter = (S.motion f).apply p.base := p.full_over
    let value := (index.map (P f).apex).apply p.base
    have baseMotion : (index.map Y).apply fullPoint.parameter = (I.motion f).apply value :=
      (congrArg (index.map Y).apply observed).trans (congrArg (fun move => move.apply p.base) (index.preserves f)).symm
    have stationarity : (exchange (I.space Y)).apply
        ((I.space Y).restrict ((I.motion f).apply value) CubeSub.weaken) =
        (I.motion f).apply ((I.space (P f).apex).restrict value CubeSub.weaken) :=
      (congrArg (fun move : Map (I.space (P f).apex) (paths (paths (I.space Y))) =>
        (exchange (I.space Y)).apply (move.apply value)) (constant_motion (I.motion f))).symm.trans
          (doubleSwap (A := I.space Y) (d := d) ((I.motion f).apply
            ((I.space (P f).apex).restrict value CubeSub.weaken)))
    exact ((over.map Y).natural fullPoint.line (swapFresh d)).symm.trans
      ((congrArg (exchange (I.space Y)).apply fullPoint.projects).trans
        ((congrArg (fun point => (exchange (I.space Y)).apply ((I.space Y).restrict point CubeSub.weaken))
          baseMotion).trans stationarity))
  starts := by
    let fullPoint := target over index ends f p
    exact ((E.space Y).compose fullPoint.line (swapFresh d) (CubeSub.close false)).trans
      ((congrArg ((E.space Y).restrict fullPoint.line) (swap_close d false)).trans
        (congrArg (fun point : ((identityArity over index ends).space Y).At d => point.val.2) p.starts))

private abbrev namedLine := names.value f (prepared over index ends f p)

include typed in
private theorem readEnd (side : Bool) :
    (E.space (P f).apex).restrict (namedLine over index ends names f p) (CubeSub.close side) =
      ((ends side).map (P f).apex).apply p.base := by
  let q := prepared over index ends f p
  let capPoint := cap over index ends f p
  let fullPoint := target over index ends f p
  let value := namedLine over index ends names f p
  have capParameter : capPoint.parameter = (S.change (P f).left).apply p.base := p.cap_over
  have fullParameter : fullPoint.parameter = (S.motion f).apply p.base := p.full_over
  apply names.ext f
  · exact ((over.map (P f).apex).natural value (CubeSub.close side)).symm.trans
      ((congrArg (fun base => (I.space (P f).apex).restrict base (CubeSub.close side)) (names.atBase f q)).trans
        ((restrict_weaken_close _ ((index.map (P f).apex).apply p.base) side).trans
          (congrArg (fun move : Morphism S I => (move.map (P f).apex).apply p.base) (typed side)).symm))
  · exact ((E.change (P f).left).natural value (CubeSub.close side)).symm.trans
      ((congrArg (fun cap => (E.space X).restrict cap (CubeSub.close side)) (names.atCap f q)).trans
        ((capPoint.endpoint side).trans
          ((congrArg ((ends side).map X).apply capParameter).trans
            (congrArg (fun move => move.apply p.base) ((ends side).natural (P f).left)).symm)))
  · have signed : (E.space Y).restrict (q.full) (CubeSub.close side).lift =
        (E.space Y).restrict fullPoint.line (CubeSub.close side) :=
      ((E.space Y).compose fullPoint.line (swapFresh d) (CubeSub.close side).lift).trans
        (congrArg ((E.space Y).restrict fullPoint.line) (swap_close_lift d side))
    exact ((E.motion f).natural value (CubeSub.close side)).symm.trans
      ((congrArg (fun full => (E.space Y).restrict full (CubeSub.close side).lift) (names.atFull f q)).trans
        (signed.trans ((fullPoint.endpoint side).trans
          ((congrArg ((ends side).map Y).apply fullParameter).trans
            (congrArg (fun move => move.apply p.base) ((ends side).preserves f)).symm))))

private def nameIdentity : ((identityArity over index ends).space (P f).apex).At d :=
  write over index ends {
    parameter := p.base
    line := namedLine over index ends names f p
    endpoint := readEnd over index ends typed names f p
    projects := names.atBase f (prepared over index ends f p) }

/-- Whole naming for a relative identity uses the operand's actual
    mapping-path names in one higher degree. The two inner faces
    follow by uniqueness of the operand names. -/
def identityNames : PointNaming (identityParameter over index ends) where
  value {_ _} f {_} p := nameIdentity over index ends typed names f p
  atBase {_ _} _ {_} _ := rfl
  atCap {_ _} f {_} p := Subtype.ext (Prod.ext p.cap_over.symm (names.atCap f (prepared over index ends f p)))
  atFull {_ Y} f {_} p := Subtype.ext (Prod.ext p.full_over.symm
    ((congrArg (exchange (E.space Y)).apply (names.atFull f (prepared over index ends f p))).trans
      (doubleSwap (A := E.space Y) (target over index ends f p).line)))
  ext {_ Y} f {d first next} atBase atCap atFull := by
    let q := read over index ends first
    let p := read over index ends next
    apply Subtype.ext
    apply Prod.ext atBase
    apply names.ext f
    · exact q.projects.trans
        ((congrArg (fun v => (I.space (P f).apex).restrict ((index.map (P f).apex).apply v) CubeSub.weaken) atBase).trans
          p.projects.symm)
    · exact congrArg (fun val : ((identityArity over index ends).space _).At d => val.val.2) atCap
    · have matched := congrArg (fun val : ((identityArity over index ends).space Y).At (d+1) => val.val.2) atFull
      exact (doubleSwap (A := E.space Y) (d := d) ((E.motion f).apply q.line)).symm.trans
        ((congrArg (exchange (E.space Y)).apply matched).trans
          (doubleSwap (A := E.space Y) (d := d) ((E.motion f).apply p.line)))

end Identity

section Transport

variable {A D S : Shape P} {over : Morphism D S} {projectionA : Morphism A S}
  (to : Morphism A D) (restore : Morphism D A)
  (to_over : to.thenMap over = projectionA)
  (undo : to.thenMap restore = Morphism.id A) (redo : restore.thenMap to = Morphism.id D)

include to_over redo in
private theorem restore_over : restore.thenMap projectionA = over := by
  apply Morphism.ext
  funext H
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun move : Morphism A S => (move.map H).apply ((restore.map H).apply point)) to_over).symm.trans
    (congrArg (over.map H).apply (congrArg (fun move : Morphism D D => (move.map H).apply point) redo))

variable {X Y : C.Obj} (f : C.Hom X Y) {d : Nat} (p : Probe projectionA f d)

include to_over in
private def along : Probe over f d where
  base := p.base
  cap := (to.map X).apply p.cap
  full := (to.map Y).apply p.full
  cap_over := (congrArg (fun move : Morphism A S => (move.map X).apply p.cap) to_over).trans p.cap_over
  full_over := (congrArg (fun move : Morphism A S => (move.map Y).apply p.full) to_over).trans p.full_over
  starts := ((to.map Y).natural p.full (CubeSub.close false)).trans
    ((congrArg (to.map Y).apply p.starts).trans (congrArg (fun move => move.apply p.cap) (to.natural f)).symm)

variable (names : PointNaming over)

include to_over undo redo in
/-- The exact three path reads are invariant under a represented
    isomorphism over their base. -/
def PointNaming.transport : PointNaming projectionA where
  value {_ _} f {_} p := (restore.map (P f).apex).apply (names.value f (along to to_over f p))
  atBase {_ _} f {_} p :=
    (congrArg (fun move : Morphism D S => (move.map (P f).apex).apply
      (names.value f (along to to_over f p))) (restore_over to restore to_over redo)).trans
      (names.atBase f (along to to_over f p))
  atCap {X _} f {_} p :=
    (congrArg (fun move => move.apply (names.value f (along to to_over f p))) (restore.natural (P f).left)).trans
      ((congrArg (restore.map X).apply (names.atCap f (along to to_over f p))).trans
        (congrArg (fun move : Morphism A A => (move.map X).apply p.cap) undo))
  atFull {_ Y} f {_} p :=
    (congrArg (fun move => move.apply (names.value f (along to to_over f p))) (restore.preserves f)).trans
      ((congrArg (restore.map Y).apply (names.atFull f (along to to_over f p))).trans
        (congrArg (fun move : Morphism A A => (move.map Y).apply p.full) undo))
  ext {X Y} f {_ first next} atBase atCap atFull := by
    let H := (P f).apex
    have equal : (to.map H).apply first = (to.map H).apply next := by
      apply names.ext f
      · exact (congrArg (fun move : Morphism A S => (move.map H).apply first) to_over).trans
          (atBase.trans (congrArg (fun move : Morphism A S => (move.map H).apply next) to_over).symm)
      · exact (congrArg (fun move => move.apply first) (to.natural (P f).left)).trans
          ((congrArg (to.map X).apply atCap).trans (congrArg (fun move => move.apply next) (to.natural (P f).left)).symm)
      · exact (congrArg (fun move => move.apply first) (to.preserves f)).trans
          ((congrArg (to.map Y).apply atFull).trans (congrArg (fun move => move.apply next) (to.preserves f)).symm)
    exact (congrArg (fun move : Morphism A A => (move.map H).apply first) undo).symm.trans
      ((congrArg (restore.map H).apply equal).trans (congrArg (fun move : Morphism A A => (move.map H).apply next) undo))

end Transport

section Compact

open SignatureNativePrefixRelativeIdentityRequests (into toNative into_parameter into_from from_into)

variable {S E I : Shape P} {over : Morphism E I} (display : Presentation over)
  (index : Morphism S I) (ends : Bool → Morphism S E)
  (typed : ∀ side, (ends side).thenMap over = index)

private abbrev shown := presentation display index ends typed
private abbrev input := SignatureNativePrefixIdentityInputs.identityArity over index ends

private abbrev unpack :=
  (shown display index ends typed).unpack.thenMap (toNative over index ends typed)

private abbrev pack :=
  (into over index ends typed).thenMap (shown display index ends typed).pack

private theorem unpack_over :
    (unpack display index ends typed).thenMap (identityParameter over index ends) =
      projection (shown display index ends typed).endpoint (shown display index ends typed).motions :=
  (shown display index ends typed).unpack_projection

private theorem pack_unpack :
    (unpack display index ends typed).thenMap (pack display index ends typed) =
      Morphism.id (shown display index ends typed).packed := by
  let named := shown display index ends typed
  apply Morphism.ext
  funext H
  apply Map.equal_of_apply_eq
  intro d point
  have exactUnpack := congrArg (fun move : Morphism _ _ => (move.map H).apply ((named.read H).forward.apply point))
    (from_into over index ends typed)
  exact (congrArg (named.read H).backward.apply exactUnpack).trans ((named.read H).backward_forward point)

private theorem unpack_pack :
    (pack display index ends typed).thenMap (unpack display index ends typed) = Morphism.id (input index ends) := by
  let named := shown display index ends typed
  apply Morphism.ext
  funext H
  apply Map.equal_of_apply_eq
  intro d point
  let request := ((into over index ends typed).map H).apply point
  exact (congrArg ((toNative over index ends typed).map H).apply ((named.read H).forward_backward request)).trans
    (congrArg (fun move : Morphism _ _ => (move.map H).apply point) (into_from over index ends typed))

/-- An arbitrary represented operand with naming induces direct
    whole-path naming for its interpreted homogeneous identity. -/
def naming (operand : PointNaming over) : Naming (shown display index ends typed).endpoint
    (shown display index ends typed).motions :=
  PointNaming.toNaming (PointNaming.transport (unpack display index ends typed) (pack display index ends typed)
    (unpack_over display index ends typed) (pack_unpack display index ends typed) (unpack_pack display index ends typed)
    (identityNames over index ends typed operand))

end Compact

section Lexical

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluated evaluatedIdentity members members_at meaning meaning_endpoint)

variable {scope : Scope.{u}} {host : Host.{u}} {site : Site P scope}
  {written first last : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)

abbrev lexicalMotions : Motions (evaluatedIdentity code motion a b) :=
  (presentation (evaluated code motion) (Morphism.id site.input) (members code motion a b) (members_at code motion a b)).motions

/-- The checked identity output is usable by the guarded path compiler
    whenever its recursively interpreted operand already has naming. -/
def lexicalNaming (operand : Naming code.endpoint motion) :
    Naming (evaluatedIdentity code motion a b) (lexicalMotions code motion a b) :=
  naming (evaluated code motion) (Morphism.id site.input) (members code motion a b)
    (members_at code motion a b) (PointNaming.ofNaming operand)

/-- Package the inherited witnesses at the literal endpoint of the
    recursively reusable lexical meaning. -/
def meaningPaths (operand : Naming code.endpoint motion) :
    (outputMotion : Motions (meaning code motion a b).endpoint) ×
      Naming (meaning code motion a b).endpoint outputMotion :=
  (meaning_endpoint code motion a b).symm ▸ ⟨lexicalMotions code motion a b, lexicalNaming code motion a b operand⟩

end Lexical

end
end NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentityPathNames
