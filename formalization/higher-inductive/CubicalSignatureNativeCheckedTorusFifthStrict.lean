import CubicalSignatureNativeCheckedTorusSynchronization
import CubicalSignatureNativeCheckedTorusFifthWitnesses

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthStrict

open BoundSides (CubeSub)
open SquareAxes (dropBoth closeJ)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive squareCode)
open SignatureNativeTorusActualMotive (CheckedComposition checked_composition)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusSquareDecode (identity readLoop decodeCube cubeValue_natural code_reads)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeCheckedTorusProofNames (observe nameCube nameCube_base nameCube_observes cube_ext)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)

universe u x y

noncomputable section

/-- The checked prefix contains two original written composition calls.
    Their selected result terms give the two sides of the fifth identity. -/
structure CheckedBoundary where
  scope : Scope.{u}
  host : Host.{u}
  reader : PrefixRead host scope
  converts : Reflexive host
  checked : ∀ side, CheckedComposition reader converts side

namespace CheckedBoundary

variable (S : CheckedBoundary.{u})

abbrev E := (data S.reader).total
abbrev projection := (data S.reader).over
abbrev point := (data S.reader).point
abbrev output (side : Bool) := (S.checked side).output
abbrev type := identity S.reader (S.output false) (S.output true)
abbrev code : Term S.scope.total russellUniverse.{u} := .named S.type.code

theorem checks : RawTerm.code S.host S.scope squareCode = some S.code :=
  code_reads S.reader S.converts (S.checked false) (S.checked true)

abbrev Proofs := (Russell.decodeFibrant S.code.name).family.total
abbrev result := (Russell.decodeFibrant S.code.name).family.projection

/-- Observe the complete selected composition, natural in every
    exterior dimension. -/
def loop (side : Bool) : Map S.scope.total (paths S.E) where
  apply := readLoop S.reader (S.output side)
  natural cube sub := congrArg (fun value : S.reader.loopIdentity.line.displayed.total.At _ => value.2.value)
    (((S.output side).term.name.thenMap S.reader.loopIdentity.proofDecode).natural cube sub)

abbrev square {d : Nat} (parameter : S.scope.total.At d) :=
  BasedSquare S.projection parameter (S.point.apply parameter) ((S.loop false).apply parameter) ((S.loop true).apply parameter)

abbrev value {d : Nat} (proof : S.Proofs.At d) := observe S.reader (S.output false) (S.output true) proof

/-- Decode a checked proof cube together with all of its named sides. -/
abbrev decoded {d : Nat} (proof : S.Proofs.At d) : S.square proof.1 :=
  decodeCube S.reader (S.output false) (S.output true) proof rfl

abbrev named {d : Nat} {p : S.scope.total.At d} (square : S.square p) : S.Proofs.At d :=
  nameCube S.reader (S.output false) (S.output true) square

theorem named_base {d : Nat} {p : S.scope.total.At d} (square : S.square p) :
    (S.named square).1 = p :=
  nameCube_base S.reader (S.output false) (S.output true) square

theorem named_value {d : Nat} {p : S.scope.total.At d} (square : S.square p) :
    S.value (S.named square) = square.value :=
  nameCube_observes S.reader (S.output false) (S.output true) square

theorem ext {d : Nat} {a b : S.Proofs.At d} (base : a.1 = b.1) (whole : S.value a = S.value b) : a = b :=
  cube_ext S.reader (S.output false) (S.output true) base whole

theorem value_natural {d e : Nat} (proof : S.Proofs.At d) (sub : CubeSub d e) :
    S.E.restrict (S.value proof) sub.lift.lift = S.value (S.Proofs.restrict proof sub) :=
  cubeValue_natural S.reader (S.output false) (S.output true) proof sub

open SignatureNativeCheckedTorusFifthWitnesses (Witnesses witnessParameter iso over_parameter write_over_parameter)

abbrev comparison := iso S.reader (S.checked false) (S.checked true)

/-- A geometric naming of the fifth member gives a complete globular
    witness at every parameter of this same model. -/
abbrev GeometricSection :=
  FamilyMap (Map.identityMap S.scope.total) (witnessParameter S.reader) (Map.identityMap S.scope.total)

def readSection (proof : MemberAt S.code.name) : S.GeometricSection where
  value := proof.term.name.thenMap S.comparison.forward
  over probe := (congrArg (fun map => map.apply (proof.term.name.apply probe))
    (over_parameter S.reader (S.checked false) (S.checked true))).trans (proof.atParameter probe)

def writeSection (name : S.GeometricSection) : MemberAt S.code.name where
  term := Term.named (name.value.thenMap S.comparison.backward)
  atParameter probe := (congrArg (fun map => map.apply (name.value.apply probe))
    (write_over_parameter S.reader (S.checked false) (S.checked true))).trans (name.over probe)

theorem read_write (name : S.GeometricSection) : (S.readSection (S.writeSection name)).value = name.value :=
  Map.equal_of_apply_eq fun probe => S.comparison.forward_backward (name.value.apply probe)

theorem write_read (proof : MemberAt S.code.name) :
    (S.writeSection (S.readSection proof)).term.name = proof.term.name :=
  Map.equal_of_apply_eq fun probe => S.comparison.backward_forward (proof.term.name.apply probe)

end CheckedBoundary

/-- A strict map of the checked fifth boundary preserves the entire
    selected output loops. This is the condition for mapping proof
    cubes by ordinary postcomposition. -/
structure BoundaryMap (S T : CheckedBoundary.{u}) where
  base : Map S.scope.total T.scope.total
  family : FamilyMap S.projection T.projection base
  point : S.point.thenMap family.value = base.thenMap T.point
  loops : ∀ side, (S.loop side).thenMap (applyPaths family.value) = base.thenMap (T.loop side)

namespace BoundaryMap

variable {S T U : CheckedBoundary.{u}} (f : BoundaryMap S T) (g : BoundaryMap T U)

def id (S : CheckedBoundary.{u}) : BoundaryMap S S where
  base := Map.identityMap _
  family := ⟨Map.identityMap _, fun _ => rfl⟩
  point := rfl
  loops _ := rfl

def thenMap : BoundaryMap S U where
  base := f.base.thenMap g.base
  family := f.family.thenFamily g.family
  point := (congrArg (fun move => move.thenMap g.family.value) f.point).trans (congrArg f.base.thenMap g.point)
  loops side := (congrArg (fun move => move.thenMap (applyPaths g.family.value)) (f.loops side)).trans
    (congrArg f.base.thenMap (g.loops side))

/-- Take the original globular square along the strict boundary map.
    Its four faces and exterior parameter are retained verbatim. -/
def square {d : Nat} {parameter : S.scope.total.At d} (cube : S.square parameter) :
    T.square (f.base.apply parameter) where
  value := f.family.value.apply cube.value
  atBase := (f.family.over cube.value).trans
    ((congrArg f.base.apply cube.atBase).trans (f.base.natural parameter (dropBoth d)).symm)
  lower :=
    (f.family.value.natural cube.value (CubeSub.close false)).trans
      ((congrArg f.family.value.apply cube.lower).trans (congrArg (fun move => move.apply parameter) (f.loops false)))
  upper :=
    (f.family.value.natural cube.value (CubeSub.close true)).trans
      ((congrArg f.family.value.apply cube.upper).trans (congrArg (fun move => move.apply parameter) (f.loops true)))
  side sign :=
    (f.family.value.natural cube.value (closeJ d sign)).trans
      ((congrArg f.family.value.apply (cube.side sign)).trans
        ((f.family.value.natural (S.point.apply parameter) CubeSub.weaken).symm.trans
          (congrArg (fun val => T.E.restrict val CubeSub.weaken)
            (congrArg (fun move => move.apply parameter) f.point))))

/-- The output action is a map on the whole decoded fifth proof family
    obtained by decoding, moving the square, and encoding it again. -/
def proofs : Map S.Proofs T.Proofs where
  apply proof := T.named (f.square (S.decoded proof))
  natural proof sub := by
    apply T.ext
    · exact (congrArg (fun val => T.scope.total.restrict val sub) (T.named_base (f.square (S.decoded proof)))).trans
        ((f.base.natural proof.1 sub).trans (T.named_base (f.square (S.decoded (S.Proofs.restrict proof sub)))).symm)
    · exact (T.value_natural _ sub).symm.trans
        ((congrArg (fun val => T.E.restrict val sub.lift.lift) (T.named_value (f.square (S.decoded proof)))).trans
          ((f.family.value.natural (S.value proof) sub.lift.lift).trans
            ((congrArg f.family.value.apply (S.value_natural proof sub)).trans
              (T.named_value (f.square (S.decoded (S.Proofs.restrict proof sub)))).symm)))

theorem proofs_base {d : Nat} (proof : S.Proofs.At d) :
    (f.proofs.apply proof).1 = f.base.apply proof.1 :=
  T.named_base (f.square (S.decoded proof))

theorem proofs_value {d : Nat} (proof : S.Proofs.At d) :
    T.value (f.proofs.apply proof) = f.family.value.apply (S.value proof) :=
  T.named_value (f.square (S.decoded proof))

theorem proofs_id : (id S).proofs = Map.identityMap S.Proofs := by
  apply Map.equal_of_apply_eq
  intro d proof
  exact S.ext ((id S).proofs_base proof) ((id S).proofs_value proof)

theorem proofs_comp : (f.thenMap g).proofs = f.proofs.thenMap g.proofs := by
  apply Map.equal_of_apply_eq
  intro d proof
  exact U.ext ((proofs_base (f.thenMap g) proof).trans
    (((proofs_base g (f.proofs.apply proof)).trans (congrArg g.base.apply (f.proofs_base proof))).symm))
    ((proofs_value (f.thenMap g) proof).trans
      (((proofs_value g (f.proofs.apply proof)).trans (congrArg g.family.value.apply (f.proofs_value proof))).symm))

attribute [local irreducible] proofs

theorem preserves_iff (a : MemberAt S.code.name) (b : MemberAt T.code.name) :
    a.term.name.thenMap f.proofs = f.base.thenMap b.term.name ↔
      ∀ {d} (cube : S.scope.total.At d),
        f.family.value.apply (S.value (a.term.name.apply cube)) =
          T.value (b.term.name.apply (f.base.apply cube)) := by
  constructor
  · intro same d cube
    have selected := congrArg (fun (move : Map S.scope.total T.Proofs) => move.apply cube) same
    exact (f.proofs_value (a.term.name.apply cube)).symm.trans (congrArg T.value selected)
  · intro same
    apply Map.equal_of_apply_eq
    intro d cube
    apply T.ext
    · exact (f.proofs_base (a.term.name.apply cube)).trans
        ((congrArg f.base.apply (a.atParameter cube)).trans (b.atParameter (f.base.apply cube)).symm)
    · exact (f.proofs_value (a.term.name.apply cube)).trans (same cube)

theorem proofs_congr {first next : BoundaryMap S T} (base : first.base = next.base)
    (family : first.family.value = next.family.value) : first.proofs = next.proofs := by
  apply Map.equal_of_apply_eq
  intro d proof
  apply T.ext
  · exact (first.proofs_base proof).trans ((congrArg (fun map => map.apply proof.1) base).trans
      (next.proofs_base proof).symm)
  · exact (first.proofs_value proof).trans ((congrArg (fun map => map.apply (S.value proof)) family).trans
      (next.proofs_value proof).symm)

end BoundaryMap
/-- A model category supplies the checked fifth boundary at every
    object and carries the original point along its displayed maps. -/
structure Diagram (C : SortCategory.{x,y}) where
  object : C.Obj → CheckedBoundary.{u}
  base : ∀ {X Y}, C.Hom X Y → Map (object X).scope.total (object Y).scope.total
  family : ∀ {X Y} (f : C.Hom X Y), FamilyMap (object X).projection (object Y).projection (base f)
  point : ∀ {X Y} (f : C.Hom X Y), (object X).point.thenMap (family f).value = (base f).thenMap (object Y).point
  base_id : ∀ X, base (C.id X) = Map.identityMap (object X).scope.total
  base_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), base (C.thenDo f g) = (base f).thenMap (base g)
  family_id : ∀ X, (family (C.id X)).value = Map.identityMap (object X).E
  family_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    (family (C.thenDo f g)).value = (family f).value.thenMap (family g).value

namespace Diagram

open RoofLocalization (Functor)

variable {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C)

abbrev PreservesSides {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ side, ((D.object X).loop side).thenMap (applyPaths (D.family f).value) =
    (D.base f).thenMap ((D.object Y).loop side)

theorem sides_id (X : C.Obj) : D.PreservesSides (C.id X) := by
  intro side
  rw [D.family_id, D.base_id]
  rfl

theorem sides_comp {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (first : D.PreservesSides f) (next : D.PreservesSides g) : D.PreservesSides (C.thenDo f g) := by
  intro side
  rw [D.family_comp, D.base_comp]
  exact (congrArg (fun move => move.thenMap (applyPaths (D.family g).value)) (first side)).trans
    (congrArg (D.base f).thenMap (next side))

def strict : SortCategory where
  Obj := C.Obj
  Hom X Y := {f : C.Hom X Y // D.PreservesSides f}
  id X := ⟨C.id X, D.sides_id X⟩
  thenDo f g := ⟨C.thenDo f.val g.val, D.sides_comp f.property g.property⟩
  id_then f := Subtype.ext (C.id_then f.val)
  then_id f := Subtype.ext (C.then_id f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

def boundaryMap {X Y : C.Obj} (f : D.strict.Hom X Y) : BoundaryMap (D.object X) (D.object Y) :=
  ⟨D.base f.val, D.family f.val, D.point f.val, f.property⟩

theorem strict_proofs_id (X : C.Obj) :
    (D.boundaryMap (D.strict.id X)).proofs = Map.identityMap (D.object X).Proofs :=
  (BoundaryMap.proofs_congr (D.base_id X) (D.family_id X)).trans BoundaryMap.proofs_id

theorem strict_proofs_comp {X Y Z : C.Obj} (f : D.strict.Hom X Y) (g : D.strict.Hom Y Z) :
    (D.boundaryMap (D.strict.thenDo f g)).proofs =
      (D.boundaryMap f).proofs.thenMap (D.boundaryMap g).proofs :=
  (BoundaryMap.proofs_congr (D.base_comp f.val g.val) (D.family_comp f.val g.val)).trans
    ((D.boundaryMap f).proofs_comp (D.boundaryMap g))

/-- An actual fifth declaration is a section of the independently
    checked result code over an existing prefix model. -/
structure Model where
  old : C.Obj
  member : MemberAt (D.object old).code.name

structure Arrow (X Y : D.Model) where
  old : D.strict.Hom X.old Y.old
  preserves : X.member.term.name.thenMap (D.boundaryMap old).proofs =
    (D.base old.val).thenMap Y.member.term.name

namespace Arrow

variable {D} {X Y Z : D.Model}

theorem ext {first next : D.Arrow X Y} (same : first.old = next.old) : first = next := by
  cases first
  cases next
  cases same
  rfl

def id (X : D.Model) : D.Arrow X X where
  old := D.strict.id X.old
  preserves :=
    (congrArg X.member.term.name.thenMap (D.strict_proofs_id X.old)).trans
      (congrArg (fun map => map.thenMap X.member.term.name) (D.base_id X.old)).symm

def thenMap (f : D.Arrow X Y) (g : D.Arrow Y Z) : D.Arrow X Z where
  old := D.strict.thenDo f.old g.old
  preserves :=
    (congrArg X.member.term.name.thenMap (D.strict_proofs_comp f.old g.old)).trans
      ((congrArg (fun map => map.thenMap (D.boundaryMap g.old).proofs) f.preserves).trans
        ((congrArg (D.base f.old.val).thenMap g.preserves).trans
          (congrArg (fun map => map.thenMap Z.member.term.name) (D.base_comp f.old.val g.old.val).symm)))

/-- The strict arrow equation is exactly preservation of the whole
    named globular square at every exterior probe. -/
theorem preserves_square_iff (f : D.strict.Hom X.old Y.old) :
    X.member.term.name.thenMap (D.boundaryMap f).proofs =
      (D.base f.val).thenMap Y.member.term.name ↔
    ∀ {d} (probe : (D.object X.old).scope.total.At d),
      (D.family f.val).value.apply ((D.object X.old).value (X.member.term.name.apply probe)) =
        (D.object Y.old).value (Y.member.term.name.apply ((D.base f.val).apply probe)) :=
  (D.boundaryMap f).preserves_iff X.member Y.member

end Arrow

def models : SortCategory where
  Obj := D.Model
  Hom := D.Arrow
  id := Arrow.id
  thenDo := Arrow.thenMap
  id_then f := Arrow.ext (D.strict.id_then f.old)
  then_id f := Arrow.ext (D.strict.then_id f.old)
  assoc f g h := Arrow.ext (D.strict.assoc f.old g.old h.old)

def forget : Functor D.models D.strict where
  obj := Model.old
  map := Arrow.old
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetPrefix : Functor D.models C where
  obj := Model.old
  map f := f.old.val
  map_id _ := rfl
  map_comp _ _ := rfl

end Diagram

namespace Native

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthLocal (localScope prefixAt)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeBoundary nativeMove family_exact localArrow original_reads)
open SignatureNativeCheckedTorusSynchronization (native_sync)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

private theorem relabel_id {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (family : F = G) :
    ((readSame family.symm).thenMap (Map.identityMap G.family.total)).thenMap (readSame family) =
      Map.identityMap F.family.total := by
  cases family
  rfl

private theorem relabel_comp {A D E : Context.{u}} {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} D}
    {H H' : Fibrant.{u+1,u} E} (first : F = F') (middle : G = G') (last : H = H')
    (f : Map F'.family.total G'.family.total) (g : Map G'.family.total H'.family.total) :
    ((readSame first.symm).thenMap (f.thenMap g)).thenMap (readSame last) =
      (((readSame first.symm).thenMap f).thenMap (readSame middle)).thenMap
        (((readSame middle.symm).thenMap g).thenMap (readSame last)) := by
  cases first
  cases middle
  cases last
  rfl

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private abbrev old := (installed site host converts).models
private abbrev reader := checkedReader site host converts
private abbrev chart (X : (old site host converts).Obj) := actualChart site host converts X
private abbrev fits (X : (old site host converts).Obj) := chosen_family site host converts X

/-- Evaluate the two original J terms in the actual rechecked four-slot
    context of an installed native model. -/
def checked (X : (old site host converts).Obj) : CheckedBoundary.{u} where
  scope := localScope (chart site host converts X)
  host := host
  reader := (prefixAt (chart site host converts X) (reader site host converts)).after
  converts := converts
  checked side := Classical.choice (checked_composition _ side converts)

private abbrev chosen (X : (old site host converts).Obj) :=
  family_exact (nativeBoundary site host converts X) (reader site host converts)
    (chart site host converts X) (fits site host converts X)

variable {X Y Z : (old site host converts).Obj} (f : (old site host converts).Hom X Y)

private abbrev base := (nativeMove site host converts f).base

private abbrev family :=
  localArrow (nativeMove site host converts f) (reader site host converts)
    (chart site host converts X) (chart site host converts Y) (fits site host converts X) (fits site host converts Y)

private abbrev native_point := (original_reads (nativeMove site host converts f) (reader site host converts)
    (chart site host converts X) (chart site host converts Y) (fits site host converts X) (fits site host converts Y)
    (native_sync site host converts X) (native_sync site host converts Y)).point

/-- Strict morphisms of the resulting fibre preserve the actual J
    endpoints and the whole original checked proof. -/
def diagram : Diagram.{u,_,_} (old site host converts) where
  object := checked site host converts
  base := base site host converts
  family := family site host converts
  point := native_point site host converts
  base_id X := site.input.change_id (display site host converts X).old
  base_comp f g := site.input.change_comp (familyArrow site host converts f).old (familyArrow site host converts g).old
  family_id X := relabel_id (chosen site host converts X)
  family_comp {X Y Z} f g := relabel_comp (chosen site host converts X) (chosen site host converts Y) (chosen site host converts Z)
    (familyArrow site host converts f).value.value (familyArrow site host converts g).value.value

abbrev models := (diagram site host converts).models

theorem checks_fifth (X : (old site host converts).Obj) :
    RawTerm.code host (localScope (chart site host converts X)) squareCode = some (checked site host converts X).code :=
  (checked site host converts X).checks

theorem code_is_selected (X : (old site host converts).Obj) :
    (checked site host converts X).code =
      SignatureNativeCheckedTorusFifthWitnesses.Native.code site host converts X :=
  Option.some.inj ((checks_fifth site host converts X).symm.trans
    (SignatureNativeCheckedTorusFifthWitnesses.checkedCode_reads (reader site host converts)
      (chart site host converts X) converts))

/-- The chosen fifth member lives in the existing native display.
    The inherited mark is the mark on the underlying four-model arrow. -/
abbrev Marked {source target : (models site host converts).Obj}
    (arrow : (models site host converts).Hom source target) : Prop :=
  (installed site host converts).Marked arrow.old.val

section Binding

open SignatureNativeCheckedTorusFifthLocal (boundScope freshCode fresh bind bound_checks bound_observes)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (observeMember)

variable (model : (models site host converts).Obj)

private abbrev field := checked site host converts model.old

/-- Bind the actual chosen fifth member in the literal evaluated
    scope. The checker reads it back through its fresh variable. -/
abbrev finish := boundScope (field site host converts model).scope (field site host converts model).code

abbrev selectedSite := bind (field site host converts model).scope (field site host converts model).code model.member

theorem fresh_checked :
    (RawTerm.elaborate host (finish site host converts model) (.variable 0)).bind Value.eraseCore =
      some (.member (freshCode (field site host converts model).scope (field site host converts model).code)
        (fresh (field site host converts model).scope (field site host converts model).code)) :=
  bound_checks (field site host converts model).scope host (field site host converts model).code

theorem fresh_observes :
    (selectedSite site host converts model).thenMap
      (observeMember (fresh (field site host converts model).scope (field site host converts model).code)) =
      observeMember model.member :=
  bound_observes (field site host converts model).scope (field site host converts model).code model.member

/-- Read the actual installed fifth section as the full modelwise
    geometric witness, using the established fifth-code presheaf
    isomorphism at the exact four-model. -/
abbrev geometric := (field site host converts model).readSection model.member

theorem geometric_reads :
    ((field site host converts model).writeSection (geometric site host converts model)).term.name =
      model.member.term.name :=
  (field site host converts model).write_read model.member

end Binding

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthStrict
