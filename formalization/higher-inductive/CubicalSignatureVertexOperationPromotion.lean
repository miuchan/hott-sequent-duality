import CubicalSignatureDerivedSeedObstruction
import CubicalSignatureRelativeSeedCylinders

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.VertexOperationPromotion

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex vertexSub pre evaluate evaluate_subst pre_congruent)
open DependentVectors.RecursiveCircle (booleanVertexSub)

universe u v w x y z

/-- The first coordinate is independently labelled at each vertex.
    The second coordinate is constant under every cube substitution. -/
abbrev Tagged (A : Type u) (D : Type v) : Presheaf.{max u v} where
  At d := (Vertex d → A) × D
  restrict cube sub := (fun v => cube.1 (pre sub v), cube.2)
  identity _ := Prod.ext rfl rfl
  compose cube first next := by
    apply Prod.ext
    · funext vertex
      apply congrArg cube.1
      funext name
      exact (evaluate_subst (first name) next vertex).symm
    · rfl
  congruent := by
    intro d e cube first next same
    exact Prod.ext (funext fun vertex => congrArg cube.1 (pre_congruent same vertex)) rfl

private theorem vertex_exact {d : Nat} (vertex : Vertex d) (zero : Vertex 0) :
    pre (vertexSub vertex) zero = vertex := by
  funext name
  unfold pre
  cases atName : vertex name <;> simp [booleanVertexSub, CubeSub.fromBasic, evaluate, atName]

private abbrev origin (d : Nat) : Vertex d := fun _ => false
private abbrev zeroVertex : Vertex 0 := Fin.elim0

variable {A : Type u} {D : Type v} {B : Type w} {E : Type x}

/-- Read the operation at its zero-dimensional cube, with the
    original discrete tag. -/
def readVertices (map : Map (Tagged A D) (Tagged B E)) (input : A × D) : B × E :=
  let output := map.apply (d := 0) (fun _ => input.1, input.2)
  (output.1 zeroVertex, output.2)

/-- Naturality reads both output components at each actual vertex. -/
theorem at_vertex (map : Map (Tagged A D) (Tagged B E))
    {d : Nat} (cube : (Tagged A D).At d) (vertex : Vertex d) :
    ((map.apply cube).1 vertex, (map.apply cube).2) = readVertices map (cube.1 vertex, cube.2) := by
  have readSource : (Tagged A D).restrict cube (vertexSub vertex) =
      (fun _ => cube.1 vertex, cube.2) :=
    Prod.ext (funext fun name => congrArg cube.1 (vertex_exact vertex name)) rfl
  have equality := (map.natural cube (vertexSub vertex)).trans
    (congrArg (map.apply (d := 0)) readSource)
  have pair := congrArg (fun output : (Tagged B E).At 0 => (output.1 zeroVertex, output.2)) equality
  have unroll : ((map.apply cube).1 vertex, (map.apply cube).2) =
      ((map.apply cube).1 (pre (vertexSub vertex) zeroVertex), (map.apply cube).2) :=
    Prod.ext (congrArg (map.apply cube).1 (vertex_exact vertex zeroVertex).symm) rfl
  exact unroll.trans pair

/-- Precisely the vertex constraint imposed by a constant output
    coordinate. The labelled output may still depend on both inputs. -/
def TagIndependent (operation : A × D → B × E) : Prop :=
  ∀ (tag : D) (first next : A), (operation (first,tag)).2 = (operation (next,tag)).2

theorem read_independent (map : Map (Tagged A D) (Tagged B E)) :
    TagIndependent (readVertices map) := by
  intro tag first next
  let edge : (Tagged A D).At 1 := (fun vertex => if vertex 0 then next else first, tag)
  have readFirst := congrArg (fun entry : B × E => entry.2) (at_vertex map edge (fun _ => false))
  have readNext := congrArg (fun entry : B × E => entry.2) (at_vertex map edge (fun _ => true))
  exact readFirst.symm.trans readNext

/-- Promote a vertex operation to an actual cubical operation.
    Tag independence makes the second coordinate invariant. -/
def promote (operation : A × D → B × E) (compatible : TagIndependent operation) :
    Map (Tagged A D) (Tagged B E) where
  apply {d} cube :=
    (fun vertex => (operation (cube.1 vertex,cube.2)).1,
      (operation (cube.1 (origin d),cube.2)).2)
  natural {d e} cube sub :=
    Prod.ext rfl (compatible cube.2 (cube.1 (origin d)) (cube.1 (pre sub (origin e))))

theorem read_promote (operation : A × D → B × E) (compatible : TagIndependent operation) :
    readVertices (promote operation compatible) = operation := by
  funext pair
  exact Prod.ext rfl rfl

theorem promote_read (map : Map (Tagged A D) (Tagged B E)) :
    promote (readVertices map) (read_independent map) = map := by
  apply Map.equal_of_apply_eq
  intro d cube
  exact Prod.ext (funext fun vertex => (congrArg Prod.fst (at_vertex map cube vertex)).symm)
    (congrArg Prod.snd (at_vertex map cube (origin d))).symm

theorem exists_extension_iff (operation : A × D → B × E) :
    (∃ map : Map (Tagged A D) (Tagged B E), readVertices map = operation) ↔ TagIndependent operation := by
  constructor
  · rintro ⟨map, rfl⟩
    exact read_independent map
  · intro compatible
    exact ⟨promote operation compatible, read_promote operation compatible⟩

theorem extension_unique {first next : Map (Tagged A D) (Tagged B E)}
    (same : readVertices first = readVertices next) : first = next := by
  have keeps : promote (readVertices first) (read_independent first) =
      promote (readVertices next) (read_independent next) := by
    simp only [same]
  exact (promote_read first).symm.trans (keeps.trans (promote_read next))

section Composition

variable {K : Type y} {L : Type z}

theorem read_then (first : Map (Tagged A D) (Tagged B E)) (next : Map (Tagged B E) (Tagged K L)) :
    readVertices (first.thenMap next) = readVertices next ∘ readVertices first := by
  funext input
  exact at_vertex next (first.apply (d := 0) (fun _ => input.1,input.2)) zeroVertex

theorem compatible_comp (first : A × D → B × E) (next : B × E → K × L)
    (earlier : TagIndependent first) (later : TagIndependent next) :
    TagIndependent (next ∘ first) := by
  intro tag a b
  let x := first (a,tag)
  let y := first (b,tag)
  exact (later x.2 x.1 y.1).trans (congrArg (fun mark => (next (y.1,mark)).2) (earlier tag a b))

/-- Composition of compatible vertex rules is realized by actual
    composition of the promoted cubical maps. -/
theorem promote_comp (first : A × D → B × E) (next : B × E → K × L)
    (earlier : TagIndependent first) (later : TagIndependent next) :
    promote (next ∘ first) (compatible_comp first next earlier later) =
      (promote first earlier).thenMap (promote next later) := by
  apply extension_unique
  rw [read_then, read_promote, read_promote, read_promote]

end Composition

/-- Allow both outputs to vary with the vertex, preserving the paired
    output of the given operation at every vertex. -/
def varyingCompletion (operation : A × D → B × E) :
    Map (Tagged A D) (Tagged (B × E) PUnit) :=
  promote (fun input => (operation input,PUnit.unit)) (fun _ _ _ => rfl)

def includeConstant : Map (Tagged B E) (Tagged (B × E) PUnit) :=
  promote (fun input : B × E => (input,PUnit.unit)) (fun _ _ _ => rfl)

theorem varying_at (operation : A × D → B × E) {d : Nat} (cube : (Tagged A D).At d) (vertex : Vertex d) :
    ((varyingCompletion operation).apply cube).1 vertex = operation (cube.1 vertex,cube.2) :=
  rfl

theorem varying_unique (operation : A × D → B × E) (maps : Map (Tagged A D) (Tagged (B × E) PUnit))
    (agrees : ∀ input, (readVertices maps input).1 = operation input) :
    maps = varyingCompletion operation := by
  apply extension_unique
  funext input
  exact Prod.ext (agrees input) (Subsingleton.elim (α := PUnit) _ _)

/-- The varying completion factors through constant tags exactly
    when the original vertex operation can retain them. -/
theorem factorsConstant_iff (operation : A × D → B × E) :
    (∃ maps : Map (Tagged A D) (Tagged B E), maps.thenMap includeConstant = varyingCompletion operation) ↔
      TagIndependent operation := by
  constructor
  · rintro ⟨maps, factor⟩
    have exact : readVertices maps = operation := by
      funext input
      exact congrArg (fun map : Map (Tagged A D) (Tagged (B × E) PUnit) => (readVertices map input).1) factor
    exact exact ▸ read_independent maps
  · intro compatible
    refine ⟨promote operation compatible, ?_⟩
    apply Map.equal_of_apply_eq
    intro d cube
    exact Prod.ext (funext fun vertex => Prod.ext rfl
      (compatible cube.2 (cube.1 (origin d)) (cube.1 vertex))) rfl

variable {T : Type y}

/-- The primitive pairs of tags forced to agree by varying the input
    labels while retaining the original source tag. -/
def ForcedTags (operation : A × D → B × E) (first next : E) : Prop :=
  ∃ (tag : D) (a b : A), (operation (a,tag)).2 = first ∧ (operation (b,tag)).2 = next

abbrev TagQuotient (operation : A × D → B × E) := Quot (ForcedTags operation)

def quotientTag (operation : A × D → B × E) (tag : E) : TagQuotient operation :=
  Quot.mk _ tag

/-- Exact equality of output tags is the equivalence relation
    generated by the forced pairs. -/
inductive GeneratedTagEquality (operation : A × D → B × E) : E → E → Prop where
  | forced {first next} : ForcedTags operation first next → GeneratedTagEquality operation first next
  | reflexive (tag : E) : GeneratedTagEquality operation tag tag
  | symmetric {first next} : GeneratedTagEquality operation first next → GeneratedTagEquality operation next first
  | transitive {first middle next} : GeneratedTagEquality operation first middle →
      GeneratedTagEquality operation middle next → GeneratedTagEquality operation first next

private def tagSetoid (operation : A × D → B × E) : Setoid E :=
  ⟨GeneratedTagEquality operation, ⟨GeneratedTagEquality.reflexive,
    GeneratedTagEquality.symmetric, GeneratedTagEquality.transitive⟩⟩

theorem quotient_eq_iff (operation : A × D → B × E) {first next : E} :
    quotientTag operation first = quotientTag operation next ↔ GeneratedTagEquality operation first next := by
  constructor
  · intro same
    let represent : TagQuotient operation → Quotient (tagSetoid operation) :=
      Quot.lift (Quotient.mk _) (fun _ _ connected => Quotient.sound (GeneratedTagEquality.forced connected))
    exact Quotient.exact (congrArg represent same)
  · intro generated
    induction generated with
    | forced proof => exact Quot.sound proof
    | reflexive tag => rfl
    | symmetric _ support => exact support.symm
    | transitive _ _ first next => exact first.trans next

def translateTags (operation : A × D → B × E) (translate : E → T) : A × D → B × T :=
  fun input => ((operation input).1,translate (operation input).2)

theorem quotient_independent (operation : A × D → B × E) :
    TagIndependent (translateTags operation (quotientTag operation)) :=
  fun tag first next => Quot.sound ⟨tag,first,next,rfl,rfl⟩

/-- There is always a natural extension after imposing just the
    tag identifications required by the vertex operation. -/
def quotientPromotion (operation : A × D → B × E) :
    Map (Tagged A D) (Tagged B (TagQuotient operation)) :=
  promote (translateTags operation (quotientTag operation)) (quotient_independent operation)

def factorTags (operation : A × D → B × E) (translate : E → T)
    (compatible : TagIndependent (translateTags operation translate)) : TagQuotient operation → T :=
  Quot.lift translate (by
    intro first next forced
    obtain ⟨tag,a,b,rfl,rfl⟩ := forced
    exact compatible tag a b)

theorem factorTags_read (operation : A × D → B × E) (translate : E → T)
    (compatible : TagIndependent (translateTags operation translate)) (tag : E) :
    factorTags operation translate compatible (quotientTag operation tag) = translate tag :=
  rfl

theorem factorTags_unique (operation : A × D → B × E) (translate : E → T)
    (compatible : TagIndependent (translateTags operation translate))
    (other : TagQuotient operation → T) (exactTags : ∀ tag, other (quotientTag operation tag) = translate tag) :
    other = factorTags operation translate compatible := by
  funext tag
  induction tag using Quot.ind with
  | mk chosen => exact exactTags chosen

/-- A tag translation admits a natural extension exactly when it
    descends through this quotient. -/
theorem tag_factor_iff (operation : A × D → B × E) (translate : E → T) :
    (∃ out : TagQuotient operation → T, ∀ tag, out (quotientTag operation tag) = translate tag) ↔
    (∃ maps : Map (Tagged A D) (Tagged B T), readVertices maps = translateTags operation translate) := by
  rw [exists_extension_iff]
  constructor
  · rintro ⟨out, reads⟩ tag first next
    exact (reads (operation (first,tag)).2).symm.trans
      ((congrArg out (quotient_independent operation tag first next)).trans (reads (operation (next,tag)).2))
  · intro compatible
    exact ⟨factorTags operation translate compatible, factorTags_read operation translate compatible⟩

def retag (translate : E → T) : Map (Tagged B E) (Tagged B T) where
  apply cube := (cube.1, translate cube.2)
  natural _ _ := rfl

theorem quotient_promotion_factor (operation : A × D → B × E) (translate : E → T)
    (compatible : TagIndependent (translateTags operation translate)) :
    (quotientPromotion operation).thenMap (retag (factorTags operation translate compatible)) =
      promote (translateTags operation translate) compatible :=
  rfl

section Endomorphism

/-- The same quotient can also be imposed on the input tags when the
    complete translated rule respects every forced pair. -/
def RespectsInputTags (operation : A × D → A × D) : Prop :=
  ∀ (label : A) {first next : D}, ForcedTags operation first next →
    translateTags operation (quotientTag operation) (label,first) =
      translateTags operation (quotientTag operation) (label,next)

def quotientOperation (operation : A × D → A × D) (respects : RespectsInputTags operation)
    (input : A × TagQuotient operation) : A × TagQuotient operation :=
  Quot.lift (fun tag => translateTags operation (quotientTag operation) (input.1,tag))
    (fun _ _ pair => respects input.1 pair) input.2

theorem quotientOperation_independent (operation : A × D → A × D) (respects : RespectsInputTags operation) :
    TagIndependent (quotientOperation operation respects) := by
  intro tag first next
  induction tag using Quot.ind with
  | mk chosen => exact quotient_independent operation chosen first next

/-- The operation on the same quotiented carrier, so its composition
    with itself is an actual cubical map. -/
def quotientEndomorphism (operation : A × D → A × D) (respects : RespectsInputTags operation) :
    Map (Tagged A (TagQuotient operation)) (Tagged A (TagQuotient operation)) :=
  promote (quotientOperation operation respects) (quotientOperation_independent operation respects)

/-- Collapse the input tags before applying the completed operation.
    The resulting cubical map is the same as the direct promotion. -/
theorem quotient_endo_factors (operation : A × D → A × D) (respects : RespectsInputTags operation) :
    (retag (quotientTag operation)).thenMap (quotientEndomorphism operation respects) =
      quotientPromotion operation :=
  rfl

/-- Extending to an endomorphism of the same quotient is possible
    exactly when the forced tag pairs respect the whole translated rule. -/
theorem quotient_endo_iff (operation : A × D → A × D) :
    (∃ maps : Map (Tagged A (TagQuotient operation)) (Tagged A (TagQuotient operation)),
      (retag (quotientTag operation)).thenMap maps = quotientPromotion operation) ↔
    RespectsInputTags operation := by
  constructor
  · rintro ⟨maps, factors⟩ label first next connected
    let firstCube : (Tagged A D).At 0 := (fun _ => label,first)
    let nextCube : (Tagged A D).At 0 := (fun _ => label,next)
    let collapse : Map (Tagged A D) (Tagged A (TagQuotient operation)) := retag (quotientTag operation)
    have same : collapse.apply firstCube = collapse.apply nextCube :=
      Prod.ext rfl (Quot.sound connected)
    have goesFirst := congrArg (fun map : Map (Tagged A D) (Tagged A (TagQuotient operation)) =>
      map.apply firstCube) factors
    have goesNext := congrArg (fun map : Map (Tagged A D) (Tagged A (TagQuotient operation)) =>
      map.apply nextCube) factors
    have exact : (quotientPromotion operation).apply firstCube = (quotientPromotion operation).apply nextCube :=
      goesFirst.symm.trans ((congrArg (maps.apply (d := 0)) same).trans goesNext)
    exact congrArg (fun cube : (Tagged A (TagQuotient operation)).At 0 => (cube.1 zeroVertex,cube.2)) exact
  · intro respects
    exact ⟨quotientEndomorphism operation respects, quotient_endo_factors operation respects⟩

private def exchange : Bool × Bool → Bool × Bool := fun x => (x.2,x.1)

/-- Restoring naturality of the output does not in general supply an
    operation on the same quotiented source. -/
theorem exchange_has_no_quotient_endomorphism :
    ¬ ∃ maps : Map (Tagged Bool (TagQuotient exchange)) (Tagged Bool (TagQuotient exchange)),
      (retag (quotientTag exchange)).thenMap maps = quotientPromotion exchange := by
  intro found
  have respects := (quotient_endo_iff exchange).mp found
  have forced : ForcedTags exchange false true := ⟨false,false,true,rfl,rfl⟩
  have different : false = true :=
    congrArg (fun answer : Bool × TagQuotient exchange => answer.1) (respects false forced)
  cases different

end Endomorphism

section Certification

open ProfileCompiler.Independent.PrefixLimits.CoverModels
open BoundSides (Dimension)

variable {L Old New : Type y}

private theorem absent {d e : Nat} (sub : CubeSub d e) :
    ¬ (Extent.formula (.bottom : Dimension d)).holds sub := by
  intro visible
  have impossible := (Extent.formula_holds (.bottom : Dimension d) sub).mp visible
  cases impossible

private def vacant (family : Presheaf.{y}) (d : Nat) : Partial family (Extent.formula (.bottom : Dimension d)) where
  value sub visible := (absent sub visible).elim
  natural sub _ visible _ := (absent sub visible).elim
  congruent {_e} {first} {_next} _ visible _ := (absent first visible).elim

/-- For an inhabited label type, a tag-only arrow has all original
    CCHM lifts exactly when it is bijective on the discrete tags. -/
theorem retag_certified_iff (anchor : L) (translate : Old → New) :
    Nonempty (CubeLifting.HasFillers (retag translate (B := L)) Cofibrations.original) ↔
      Function.Injective translate ∧ Function.Surjective translate := by
  constructor
  · rintro ⟨lifts⟩
    constructor
    · intro first next exactTag
      let old : (Tagged L Old).At 0 := (fun _ => anchor,first)
      let fresh : (Tagged L Old).At 0 := (fun _ => anchor,next)
      let parameter : (Tagged L New).At 0 := (fun _ => anchor,translate first)
      let line := RelativeSeedCylinders.fillOriginalLine old fresh (Extent.formula (.bottom : Dimension 0))
        (fun sub visible => (absent sub visible).elim) (retag translate) parameter lifts ⟨.bottom,rfl⟩
        rfl (Prod.ext rfl exactTag.symm)
      exact (congrArg (fun point : (Tagged L Old).At 0 => point.2) line.lower).symm.trans
        (congrArg (fun point : (Tagged L Old).At 0 => point.2) line.upper)
    · intro tag
      let parameter : (Tagged L New).At 0 := (fun _ => anchor,tag)
      let selected := lifts (Extent.formula .bottom) ⟨.bottom,rfl⟩ parameter (vacant (Tagged L Old) 0)
        (fun sub visible => (absent sub visible).elim)
      exact ⟨selected.value.2, congrArg (fun point : (Tagged L New).At 0 => point.2) selected.over⟩
  · rintro ⟨injective, onto⟩
    refine ⟨fun extent _ parameter boundary square => ?_⟩
    let backwards := Classical.choose (onto parameter.2)
    have read : translate backwards = parameter.2 := Classical.choose_spec (onto parameter.2)
    refine ⟨(parameter.1,backwards), Prod.ext rfl read, ?_⟩
    intro e probe visible
    have exact := square probe visible
    exact Prod.ext (congrArg (fun point : (Tagged L New).At e => point.1) exact).symm
      (injective (read.trans (congrArg (fun point : (Tagged L New).At e => point.2) exact).symm))

end Certification

namespace AcceptedVertexOperation

open ProfileCompiler.Independent.PrefixLimits.CoverModels.DerivedSeedObstruction
  (accepted operation terminalRows terminalModel)

noncomputable abbrev actualCarrier : Presheaf.{0} := terminalModel.carrier.carrier ()

theorem actualCarrier_shape : actualCarrier = Tagged Bool Bool := rfl

abbrev inputSlot : (accepted.signature.head operation).inputs.scope.Variable := .inr PUnit.unit

/-- Read the actual output row selected by these two input coordinates. -/
def actualOperation (input : Bool × Bool) : Bool × Bool :=
  let row : terminalRows.Row operation := (fun _ => input.1,input.2)
  let out := terminalRows.output (op := operation) row
  (out.1 zeroVertex,out.2)

theorem actualOperation_rule (input : Bool × Bool) : actualOperation input = (false,input.1) := by
  cases input
  rfl

theorem actualOperation_obstructed : ¬ TagIndependent (actualOperation) := by
  intro compatible
  have refuses := compatible false false true
  change false = true at refuses
  cases refuses

/-- The actual accepted zero-cube unary rule is not the restriction
    of any natural endomorphism of its same cubical carrier. -/
theorem no_natural_operation (maps : Map actualCarrier actualCarrier)
    (computes : ∀ row : terminalRows.Row operation,
      maps.apply (d := 0) (terminalRows.input row inputSlot) = terminalRows.output row) : False := by
  let asTagged : Map (Tagged Bool Bool) (Tagged Bool Bool) := maps
  have same : readVertices asTagged = actualOperation := by
    funext input
    let row : terminalRows.Row operation := (fun _ => input.1,input.2)
    exact congrArg (fun result : (Tagged Bool Bool).At 0 => (result.1 zeroVertex,result.2)) (computes row)
  exact actualOperation_obstructed (same ▸ read_independent asTagged)

theorem tag_identified :
    quotientTag actualOperation false = quotientTag actualOperation true :=
  Quot.sound ⟨false,false,true,rfl,rfl⟩

/-- The least constant-tag quotient restores the operation, with its
    original first output and exact quotiented tag at each actual row. -/
theorem quotiented_row (row : terminalRows.Row operation) :
    (quotientPromotion actualOperation).apply (d := 0) (terminalRows.input row inputSlot) =
      (retag (quotientTag actualOperation) (B := Bool)).apply (terminalRows.output row) := by
  rcases row with ⟨table,tag⟩
  exact Prod.ext (funext fun _ => rfl) (congrArg (fun vertex => quotientTag actualOperation (table vertex))
    (show origin 0 = zeroVertex from funext fun name => name.elim0))

theorem actualTags_respected : RespectsInputTags actualOperation := by
  intro label first next _
  rfl

def restoredOperation : Map (Tagged Bool (TagQuotient actualOperation)) (Tagged Bool (TagQuotient actualOperation)) :=
  quotientEndomorphism actualOperation actualTags_respected

theorem restored_computes (row : terminalRows.Row operation) :
    restoredOperation.apply (d := 0)
      ((retag (quotientTag actualOperation) (B := Bool)).apply (terminalRows.input row inputSlot)) =
      (retag (quotientTag actualOperation) (B := Bool)).apply (terminalRows.output row) := by
  have factors := quotient_endo_factors actualOperation actualTags_respected
  exact (congrArg (fun maps => maps.apply (d := 0) (terminalRows.input row inputSlot)) factors).trans
    (quotiented_row row)

/-- The exact algebraic repair collapses the two old discrete tags,
    so its comparison map cannot have the certified CCHM lifts. -/
theorem quotient_not_certified :
    ¬ Nonempty (ProfileCompiler.Independent.PrefixLimits.CoverModels.CubeLifting.HasFillers
      (retag (quotientTag actualOperation) (B := Bool)) Cofibrations.original) := by
  intro lifts
  have injective := ((retag_certified_iff false (quotientTag actualOperation)).mp lifts).1
  exact Bool.noConfusion (injective tag_identified)

end AcceptedVertexOperation

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.VertexOperationPromotion
