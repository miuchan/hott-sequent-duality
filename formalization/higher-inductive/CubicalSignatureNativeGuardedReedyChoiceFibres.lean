import CubicalSignatureNativeJointRoofReplacement
import CubicalSignatureNativeGuardedRankedRules
import CubicalSignatureMarkedSubcategoryCofinality
import CubicalSignatureNativeGuardedChoiceSimplexFibres
import CubicalSignatureNativePrefixPathSquareAction
import CubicalSignatureNativeJointRoofMarkedFactor
import CubicalSignatureNativeGuardedChoiceBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeGuardedReedyChoiceFibres

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow TerminalFibres adjoin forgetRoof forgetRefinement Choices)
open SignatureNativeGuardedChoiceNerve (Object Refinement forget)
open SignatureNativeGuardedChoiceSimplexFibres (Assignment)
open SignatureNativeGuardedRankedRules (ruleAt constant realize interpret realize_interpret)
open SignatureNativeJointRoofReplacement (Reedy reedyCategory identityJoint)
open SignatureNativeJointRoofMarkedFactor (AmbientRight)
open SignatureNativePrefixPathSquareAction (Action Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open BoundSides (CubeSub)
open SignatureAlgebraMapCubes (time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)
  (names : Naming entry motion) (terminal : TerminalFibres rule old.terminal.obj)
  (base : old.Supported D) (support : EndpointSupport old entry)

/-- The terminal guarded fields are still the original ones after
    adding passive exterior coordinates. -/
def terminalAt (rank : Nat) : TerminalFibres (ruleAt rule rank) old.terminal.obj where
  chosen point := terminal.chosen point.1
  unique point := terminal.unique point.1

abbrev clocked (rank : Nat) := adjoin (ruleAt rule rank) names (terminalAt terminal rank) base support

section Geometry

variable (action : Action old)
  (input : ∀ {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V} (square : Square old f g),
    Compatible f g square.target (action.map square) rule.input)
  (result : ∀ {X Y U V : old.models.Obj} {f : old.models.Hom X Y} {g : old.models.Hom U V} (square : Square old f g),
    Compatible f g square.target (action.map square) (total entry motion))

/-- Clocked guarded models use the actual earlier path square. Its
    whole input trajectory carries each passive clock unchanged. -/
def clockAction (rank : Nat) : Action (clocked names terminal base support rank) :=
  action.adjoinGuardOfCompatible
    (fun {_X _Y _U _V f g} square => Map.equal_of_apply_eq fun point => by
      let tick := (representable rank).restrict point.2 CubeSub.weaken
      change (((rule.input.change (action.map square)).thenMap (rule.input.motion g)).apply point.1, tick) =
        (((rule.input.motion f).thenMap (BrownMappingPaths.applyPaths (rule.input.change square.target))).apply point.1, tick)
      exact congrArg (fun value => (value, tick)) (congrArg (fun map => map.apply point.1) (input square)))
    result names (terminalAt terminal rank) base support

/-- The actual original upper path-refinement marks are inherited by the
    clocked guarded prefix without any new chosen matches. -/
theorem clockAmbientRight (rank : Nat) (earlier : AmbientRight old) : AmbientRight (clocked names terminal base support rank) :=
  fun move after composed marked => earlier move.old after.old composed marked

/-- The simultaneous identity-path fibration at a clocked guarded
    object is exactly the one at its earlier object. -/
def clockIdentityFib (rank : Nat) (earlier : ∀ X : old.models.Obj, old.Fibration (identityJoint old X))
    (model : (clocked names terminal base support rank).models.Obj) :
    (clocked names terminal base support rank).Fibration (identityJoint (clocked names terminal base support rank) model) :=
  earlier model.old

end Geometry

private abbrev Old := reedyCategory old source.old target.old
private abbrev marks {A B : (Old source target).Obj} (f : (Old source target).Hom A B) := old.Marked f.value

abbrev EarlierMarked := SignatureMarkedSubcategoryCofinality.category (marks source target)
  (fun a => old.identityMarked a.roof.apex) (fun first next => old.composeMarked first next)

def earlierRead : Functor (EarlierMarked source target) (SignatureNativeGuardedChoiceProjection.Earlier source target) where
  obj object := object.roof
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev Clock (rank : Nat) := reedyCategory (clocked names terminal base support rank)
  (constant rule rank source) (constant rule rank target)

private abbrev clockMarks {rank : Nat} {A B : (Clock source target names terminal base support rank).Obj}
    (f : (Clock source target names terminal base support rank).Hom A B) := old.Marked f.value.old

abbrev GuardedMarked (rank : Nat) := SignatureMarkedSubcategoryCofinality.category
  (clockMarks source target names terminal base support (rank := rank))
  (fun a => old.identityMarked a.roof.apex.old) (fun first next => old.composeMarked first next)

variable {source target}
variable {rank : Nat}

private def forgetObject (chosen : (GuardedMarked source target names terminal base support rank).Obj) :
    (EarlierMarked source target).Obj :=
  ⟨forgetRoof (constant rule rank source) (constant rule rank target) chosen.roof, chosen.fib⟩

/-- The old jointly fibrant object and its selected operations are
    exactly retained when reading a clocked guarded roof. -/
def forgetClocked (rank : Nat) : Functor (GuardedMarked source target names terminal base support rank) (EarlierMarked source target) where
  obj := forgetObject names terminal base support
  map f := ⟨forgetRefinement (constant rule rank source) (constant rule rank target) f.val, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def readClocked (rank : Nat) : Functor (GuardedMarked source target names terminal base support rank)
    (SignatureNativeGuardedChoiceNerve.category source target rank) where
  obj object := (interpret source target).obj object.roof
  map f := (interpret source target).map f.val
  map_id object := (interpret source target).map_id object.roof
  map_comp f g := (interpret source target).map_comp f.val g.val

theorem read_forgets (rank : Nat) : (readClocked names terminal base support rank).comp (forget rank) =
    (forgetClocked names terminal base support rank).comp (earlierRead source target) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

variable {length : Nat} (oldSimplex : Nerve.Simplex (EarlierMarked source target) length)

private abbrev earlier := Nerve.map (earlierRead source target) oldSimplex

abbrev Fibre (rank : Nat) := {simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) length //
  Nerve.map (forgetClocked names terminal base support rank) simplex = oldSimplex}

/-- Read an original marked clocked Reedy simplex as a literal exterior
    assignment over the very same earlier marked ordinal simplex. -/
def readFibre (value : Fibre names terminal base support oldSimplex rank) : (Assignment.fibreSpace (earlier oldSimplex)).At rank :=
  ⟨Nerve.map (readClocked names terminal base support rank) value.val,
    (congrArg (fun map => Nerve.map map value.val) (read_forgets names terminal base support (source := source) (target := target) rank)).trans
      (congrArg (Nerve.map (earlierRead source target)) value.property)⟩

variable (value : Assignment (earlier oldSimplex) rank)

private def nameObject (vertex : Fin (length + 1)) : (GuardedMarked source target names terminal base support rank).Obj :=
  let realized := (realize source target).obj ⟨(oldSimplex.obj vertex).roof, value.value vertex⟩
  ⟨realized, (oldSimplex.obj vertex).fib⟩

private def nameArrow {i j : Fin (length + 1)} (edge : (Nerve.ordinal length).Hom i j) :
    (GuardedMarked source target names terminal base support rank).Hom
      (nameObject names terminal base support oldSimplex value i) (nameObject names terminal base support oldSimplex value j) :=
  let original := oldSimplex.map edge
  let lifted := (realize source target).map (⟨original.val, value.compatible edge⟩ : Refinement
    ⟨(oldSimplex.obj i).roof, value.value i⟩ ⟨(oldSimplex.obj j).roof, value.value j⟩)
  ⟨lifted, original.property⟩

private theorem nameArrow_ext {i j : Fin (length + 1)}
    {first next : (GuardedMarked source target names terminal base support rank).Hom
      (nameObject names terminal base support oldSimplex value i) (nameObject names terminal base support oldSimplex value j)}
    (same : first.val.value.old = next.val.value.old) : first = next :=
  Subtype.ext (Cocycle.Refinement.ext (D := (clocked names terminal base support rank).models)
    (clocked names terminal base support rank).Marked (Arrow.ext same))

/-- Reconstruct the strict clocked guarded Reedy simplex. At each
    vertex use the actual earlier joint fibration supplied by the base. -/
def nameAssignment : Nerve.Simplex (GuardedMarked source target names terminal base support rank) length where
  obj := nameObject names terminal base support oldSimplex value
  map := nameArrow names terminal base support oldSimplex value
  map_id i := nameArrow_ext names terminal base support oldSimplex value
    (congrArg (fun arrow => arrow.val.value) (oldSimplex.map_id i))
  map_comp f g := nameArrow_ext names terminal base support oldSimplex value
    (congrArg (fun arrow => arrow.val.value) (oldSimplex.map_comp f g))

theorem name_reads : Nerve.map (forgetClocked names terminal base support rank)
    (nameAssignment names terminal base support oldSimplex value) = oldSimplex := by
  cases oldSimplex
  rfl

def nameFibre (point : (Assignment.fibreSpace (earlier oldSimplex)).At rank) : Fibre names terminal base support oldSimplex rank :=
  ⟨nameAssignment names terminal base support oldSimplex (Assignment.fromFibre point),
    name_reads names terminal base support oldSimplex (Assignment.fromFibre point)⟩

theorem read_named : Nerve.map (readClocked names terminal base support rank)
    (nameAssignment names terminal base support oldSimplex value) = value.lift :=
  congrArg (fun map => Nerve.map map value.lift) (realize_interpret source target)

theorem read_name (point : (Assignment.fibreSpace (earlier oldSimplex)).At rank) :
    readFibre names terminal base support oldSimplex (nameFibre names terminal base support oldSimplex point) = point :=
  Subtype.ext ((read_named names terminal base support oldSimplex (Assignment.fromFibre point)).trans
    (congrArg Subtype.val (Assignment.toFibre_fromFibre point)))

private theorem hom_heq {A B A' B' : (GuardedMarked source target names terminal base support rank).Obj}
    (first : A = A') (next : B = B')
    {f : (GuardedMarked source target names terminal base support rank).Hom A B}
    {g : (GuardedMarked source target names terminal base support rank).Hom A' B'}
    (same : HEq f.val.value.old g.val.value.old) : HEq f g := by
  cases first
  cases next
  exact heq_of_eq (Subtype.ext (Cocycle.Refinement.ext (D := (clocked names terminal base support rank).models)
    (clocked names terminal base support rank).Marked (Arrow.ext (eq_of_heq same))))

theorem name_read (point : Fibre names terminal base support oldSimplex rank) :
    nameFibre names terminal base support oldSimplex (readFibre names terminal base support oldSimplex point) = point := by
  rcases point with ⟨found, reads⟩
  cases reads
  apply Subtype.ext
  let original := Nerve.map (forgetClocked names terminal base support rank) found
  let chosen := Assignment.fromFibre (readFibre names terminal base support original ⟨found, rfl⟩)
  have objects (i : Fin (length + 1)) : (nameAssignment names terminal base support original chosen).obj i = found.obj i := by
    change ⟨(realize source target).obj ((interpret source target).obj (found.obj i).roof), (found.obj i).fib⟩ = found.obj i
    generalize found.obj i = object
    rcases object with ⟨⟨⟨apex, value, over, onBoundary⟩, ⟨left, leftReads⟩, ⟨right, rightReads⟩, cover⟩, fib⟩
    rfl
  apply Functor.ext_pointwise objects
  intro a b arrow
  exact hom_heq names terminal base support (objects a) (objects b) HEq.rfl

/-- The exact marked Reedy fibre is the original whole exterior choice
    fibre. The chosen joint fibration at each vertex is retained on
    the read/name round trip. -/
def chart (rank : Nat) : PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport.ChoiceIso
    (Fibre names terminal base support oldSimplex rank) ((Assignment.fibreSpace (earlier oldSimplex)).At rank) where
  forward := readFibre names terminal base support oldSimplex
  backward := nameFibre names terminal base support oldSimplex
  back_forward := name_read names terminal base support oldSimplex
  forward_back := read_name names terminal base support oldSimplex

private theorem read_injective {first next : Fibre names terminal base support oldSimplex rank}
    (same : readFibre names terminal base support oldSimplex first = readFibre names terminal base support oldSimplex next) :
    first = next :=
  (name_read names terminal base support oldSimplex first).symm.trans
    ((congrArg (nameFibre names terminal base support oldSimplex) same).trans (name_read names terminal base support oldSimplex next))

/-- Exterior substitution of an actual clocked Reedy simplex reads its
    cubical choice, substitutes the clock, and restores its named strict
    roofs using the same selected old Reedy witnesses. -/
def expand {degree : Nat} (point : Fibre names terminal base support oldSimplex rank) (sub : CubeSub rank degree) :
    Fibre names terminal base support oldSimplex degree :=
  nameFibre names terminal base support oldSimplex
    ((Assignment.fibreSpace (earlier oldSimplex)).restrict (readFibre names terminal base support oldSimplex point) sub)

theorem expand_reads {degree : Nat} (point : Fibre names terminal base support oldSimplex rank) (sub : CubeSub rank degree) :
    readFibre names terminal base support oldSimplex (expand names terminal base support oldSimplex point sub) =
      (Assignment.fibreSpace (earlier oldSimplex)).restrict (readFibre names terminal base support oldSimplex point) sub :=
  read_name names terminal base support oldSimplex _

/-- The marked Reedy nerve fibre carries the full exterior action. -/
def fibreSpace : Context.{u} where
  At rank := Fibre names terminal base support oldSimplex rank
  restrict := expand names terminal base support oldSimplex
  identity point := by
    apply read_injective names terminal base support oldSimplex
    rw [expand_reads]
    exact (Assignment.fibreSpace (earlier oldSimplex)).identity _
  compose point first next := by
    apply read_injective names terminal base support oldSimplex
    rw [expand_reads, expand_reads, expand_reads]
    exact (Assignment.fibreSpace (earlier oldSimplex)).compose _ first next
  congruent := by
    intro a b point first next same
    apply read_injective names terminal base support oldSimplex
    rw [expand_reads, expand_reads]
    exact (Assignment.fibreSpace (earlier oldSimplex)).congruent _ same

/-- The read/name identification is natural in all exterior dimensions,
    with the actual old diagrams and original marks fixed. -/
def cubicalChart : CubicalMaps.Iso (fibreSpace names terminal base support oldSimplex) (Assignment.fibreSpace (earlier oldSimplex)) where
  forward := ⟨readFibre names terminal base support oldSimplex, fun point sub => (expand_reads names terminal base support oldSimplex point sub).symm⟩
  backward := ⟨nameFibre names terminal base support oldSimplex, fun point sub =>
    congrArg (nameFibre names terminal base support oldSimplex)
      (congrArg (fun lifted => (Assignment.fibreSpace (earlier oldSimplex)).restrict lifted sub)
        (read_name names terminal base support oldSimplex point))⟩
  backward_forward := name_read names terminal base support oldSimplex
  forward_backward := read_name names terminal base support oldSimplex

section Ordinal

variable {n : Nat} (shape : Nerve.OrdinalMap n length)

def ordinal (point : Fibre names terminal base support oldSimplex rank) :
    Fibre names terminal base support (Nerve.restrict oldSimplex shape) rank :=
  ⟨Nerve.restrict point.val shape, congrArg (fun value => Nerve.restrict value shape) point.property⟩

/-- Reading the actual marked Reedy fibre also commutes with every
    ordinary ordinal substitution. -/
theorem read_ordinal (point : Fibre names terminal base support oldSimplex rank) :
    (readFibre names terminal base support (Nerve.restrict oldSimplex shape)
      (ordinal names terminal base support oldSimplex shape point)).val =
    Nerve.restrict (readFibre names terminal base support oldSimplex point).val shape := rfl

def ordinalMap : Map (fibreSpace names terminal base support oldSimplex)
    (fibreSpace names terminal base support (Nerve.restrict oldSimplex shape)) where
  apply := ordinal names terminal base support oldSimplex shape
  natural point sub := by
    apply read_injective names terminal base support (Nerve.restrict oldSimplex shape)
    apply Subtype.ext
    change (readFibre names terminal base support _ (expand names terminal base support _
      (ordinal names terminal base support oldSimplex shape point) sub)).val =
      (readFibre names terminal base support _ (ordinal names terminal base support oldSimplex shape
        (expand names terminal base support oldSimplex point sub))).val
    refine (congrArg Subtype.val (expand_reads names terminal base support _ _ sub)).trans ?_
    change (SignatureNativeGuardedChoiceNerve.nerve source target n).restrict
      (readFibre names terminal base support _ (ordinal names terminal base support oldSimplex shape point)).val sub = _
    exact (congrArg (fun simplex => (SignatureNativeGuardedChoiceNerve.nerve source target n).restrict simplex sub)
      (read_ordinal names terminal base support oldSimplex shape point)).trans
      ((SignatureNativeGuardedChoiceNerve.nerve_ordinal sub shape (readFibre names terminal base support oldSimplex point).val).symm.trans
        ((congrArg (fun simplex => Nerve.restrict simplex shape) (congrArg Subtype.val
          (expand_reads names terminal base support oldSimplex point sub))).symm.trans
          (read_ordinal names terminal base support oldSimplex shape (expand names terminal base support oldSimplex point sub)).symm))

end Ordinal

section Total

variable (source target)

abbrev IdentityTotal (length : Nat) := SignatureNativeGuardedChoiceBaseChange.total (earlierRead source target)
  (Nerve.identity (SignatureNativeGuardedChoiceProjection.Earlier source target)) length

variable {source target}

/-- The actual marked guarded Reedy simplex gives exactly a point of
    the full synchronized identity comparison over the earlier category. -/
def readTotal (simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) length) :
    (IdentityTotal source target length).At rank :=
  ⟨Nerve.map (forgetClocked names terminal base support rank) simplex,
    readFibre names terminal base support _ ⟨simplex, rfl⟩⟩

def nameTotal (point : (IdentityTotal source target length).At rank) :
    Nerve.Simplex (GuardedMarked source target names terminal base support rank) length :=
  (nameFibre names terminal base support point.1 point.2).val

private theorem read_named_fibre (point : Fibre names terminal base support oldSimplex rank) :
    readTotal names terminal base support point.val = ⟨oldSimplex, readFibre names terminal base support oldSimplex point⟩ := by
  rcases point with ⟨value, same⟩
  cases same
  rfl

theorem read_nameTotal (point : (IdentityTotal source target length).At rank) :
    readTotal names terminal base support (nameTotal names terminal base support point) = point :=
  (read_named_fibre names terminal base support point.1 (nameFibre names terminal base support point.1 point.2)).trans
    (Sigma.ext rfl (heq_of_eq (read_name names terminal base support point.1 point.2)))

theorem name_readTotal (simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) length) :
    nameTotal names terminal base support (readTotal names terminal base support simplex) = simplex :=
  congrArg Subtype.val (name_read names terminal base support _ ⟨simplex, rfl⟩)

private theorem total_injective {first next : Nerve.Simplex (GuardedMarked source target names terminal base support rank) length}
    (same : readTotal names terminal base support first = readTotal names terminal base support next) : first = next :=
  (name_readTotal names terminal base support first).symm.trans
    ((congrArg (nameTotal names terminal base support) same).trans (name_readTotal names terminal base support next))

private def restrictTotal {degree : Nat}
    (simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) length) (sub : CubeSub rank degree) :
    Nerve.Simplex (GuardedMarked source target names terminal base support degree) length :=
  nameTotal names terminal base support ((IdentityTotal source target length).restrict (readTotal names terminal base support simplex) sub)

private theorem restrict_total_reads {degree : Nat}
    (simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) length) (sub : CubeSub rank degree) :
    readTotal names terminal base support (restrictTotal names terminal base support simplex sub) =
      (IdentityTotal source target length).restrict (readTotal names terminal base support simplex) sub :=
  read_nameTotal names terminal base support _

variable (source target)

/-- The marked Reedy strict nerves in every clocked rank carry their
    actual exterior substitutions through the normalized field chart. -/
def strictNerve (length : Nat) : Context.{u} where
  At rank := Nerve.Simplex (GuardedMarked source target names terminal base support rank) length
  restrict := restrictTotal names terminal base support
  identity point := by
    apply total_injective names terminal base support
    exact (restrict_total_reads names terminal base support point CubeSub.identity).trans ((IdentityTotal source target length).identity _)
  compose point first next := by
    apply total_injective names terminal base support
    exact (restrict_total_reads names terminal base support _ next).trans
      ((congrArg (fun point => (IdentityTotal source target length).restrict point next)
        (restrict_total_reads names terminal base support _ first)).trans
        (((IdentityTotal source target length).compose _ first next).trans
          (restrict_total_reads names terminal base support _ (first.thenDo next)).symm))
  congruent := by
    intro _ _ point first next same
    apply total_injective names terminal base support
    exact (restrict_total_reads names terminal base support _ first).trans
      (((IdentityTotal source target length).congruent _ same).trans (restrict_total_reads names terminal base support _ next).symm)

/-- The whole identity comparison is the actual marked Reedy nerve in
    every pair of degrees, including the selected joint-fibration data. -/
def totalIso (length : Nat) : CubicalMaps.Iso (strictNerve source target names terminal base support length)
    (IdentityTotal source target length) where
  forward := ⟨readTotal names terminal base support, fun point sub => (restrict_total_reads names terminal base support point sub).symm⟩
  backward := ⟨nameTotal names terminal base support, fun point sub =>
    congrArg (nameTotal names terminal base support) (congrArg (fun sectionValue => (IdentityTotal source target length).restrict sectionValue sub)
      (read_nameTotal names terminal base support point))⟩
  backward_forward := name_readTotal names terminal base support
  forward_backward := read_nameTotal names terminal base support

theorem total_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m)
    (simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) m) :
    readTotal names terminal base support (Nerve.restrict simplex shape) =
      (SignatureNativeGuardedChoiceBaseChange.ordinal (earlierRead source target)
        (Nerve.identity (SignatureNativeGuardedChoiceProjection.Earlier source target)) shape).apply
      (readTotal names terminal base support simplex) := rfl

theorem total_earlierRead {n : Nat} (simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) n) :
    (readTotal names terminal base support simplex).1 = Nerve.map (forgetClocked names terminal base support rank) simplex := rfl

theorem total_fieldRead {n : Nat} (simplex : Nerve.Simplex (GuardedMarked source target names terminal base support rank) n) :
    (readTotal names terminal base support simplex).2.val = Nerve.map (readClocked names terminal base support rank) simplex := rfl

/-- The two-index comparison uses the original ordinal restrictions
    of the strict nerve along all exterior substitutions. -/
def strictOrdinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    Map (strictNerve source target names terminal base support m) (strictNerve source target names terminal base support n) where
  apply simplex := Nerve.restrict simplex shape
  natural point sub := by
    apply total_injective names terminal base support
    change readTotal names terminal base support (restrictTotal names terminal base support (Nerve.restrict point shape) sub) =
      readTotal names terminal base support (Nerve.restrict (restrictTotal names terminal base support point sub) shape)
    let maps := SignatureNativeGuardedChoiceBaseChange.ordinal (earlierRead source target)
      (Nerve.identity (SignatureNativeGuardedChoiceProjection.Earlier source target)) shape
    exact (restrict_total_reads names terminal base support (Nerve.restrict point shape) sub).trans
      ((congrArg (fun value => (IdentityTotal source target n).restrict value sub)
        (total_ordinal source target names terminal base support shape point)).trans
        ((maps.natural (readTotal names terminal base support point) sub).trans
          ((congrArg maps.apply (restrict_total_reads names terminal base support point sub)).symm.trans
            (total_ordinal source target names terminal base support shape (restrictTotal names terminal base support point sub)).symm)))

theorem totalIso_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (strictOrdinal source target names terminal base support shape).thenMap (totalIso source target names terminal base support n).forward =
      (totalIso source target names terminal base support m).forward.thenMap
        (SignatureNativeGuardedChoiceBaseChange.ordinal (earlierRead source target)
          (Nerve.identity (SignatureNativeGuardedChoiceProjection.Earlier source target)) shape) :=
  Map.equal_of_apply_eq fun simplex => total_ordinal source target names terminal base support shape simplex

end Total

end
end NatCubical.Glue.Sections.SignatureNativeGuardedReedyChoiceFibres
