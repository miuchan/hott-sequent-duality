import CubicalSignaturePrintedFiniteCarrier
import CubicalSignatureAdaptiveRoofNerves

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedPrefixRoofs

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open OrderedUnion
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels (Span Roof LeftLeg)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe m u v w x

private theorem row_ext {K : SortCategory.{m,m}} {S : DirectedStages.{m}}
    {C : DiagramChain.{m,m,m,m} S K} {sig : Signature K} {X Y : Diagram.{m,m,m} K}
    {source : DemandInterpretation (sig.profile C) X}
    {target : DemandInterpretation (sig.profile C) Y} {carrier : DiagramMap X Y}
    {first next : DemandInterpretation.Map source target carrier}
    (same : ∀ op row, first.row (op := op) row = next.row (op := op) row) :
    first = next := by
  cases first with
  | mk f i o =>
    cases next with
    | mk f' i' o' =>
      have aligned : @f = @f' := funext fun op => funext (same op)
      cases aligned
      rfl

section Witnesses

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S K} (book : Catalogue.{m,0} Nat K)
  {X Y : Diagram.{m,m,m} K}
  (source : book.UnionRows C X) (target : book.UnionRows C Y)
  (carrier : DiagramMap X Y)

/-- Actual row choices, compatible on the nose at every prefix.
    The underlying diagram map is a single shared map. -/
structure PrefixMap where
  mapAt : ∀ n : Nat, DemandInterpretation.Map (Catalogue.restrict n source) (Catalogue.restrict n target) carrier
  compatible : ∀ {n k : Nat} (le : n ≤ k), Catalogue.restrictMapAlong le (mapAt k) = mapAt n

namespace PrefixMap

variable {book source target carrier}

theorem ext {first next : PrefixMap book source target carrier}
    (same : ∀ n op row, (first.mapAt n).row (op := op) row = (next.mapAt n).row (op := op) row) :
    first = next := by
  cases first with
  | mk before depsBefore =>
    cases next with
    | mk after depsAfter =>
      have copy : before = after := funext fun n => row_ext (first := before n) (next := after n) (same n)
      cases copy
      rfl

def restrict (move : DemandInterpretation.Map source target carrier) :
    PrefixMap book source target carrier where
  mapAt n := Catalogue.restrictMap n move
  compatible _ := rfl

def assemble (parts : PrefixMap book source target carrier) :
    DemandInterpretation.Map source target carrier where
  row {op} row := (parts.mapAt (book.birth op)).row (op := book.atBirth op) row
  input {op} row slot := (parts.mapAt (book.birth op)).input (op := book.atBirth op) row slot
  output {op} row := (parts.mapAt (book.birth op)).output (op := book.atBirth op) row

theorem assemble_restrict (move : DemandInterpretation.Map source target carrier) :
    (restrict move).assemble = move := rfl

theorem restrict_assemble (parts : PrefixMap book source target carrier) :
    restrict parts.assemble = parts := by
  apply ext
  intro n op row
  have read := parts.compatible op.1.property
  exact congrArg (fun maps => maps.row (op := book.atBirth (book.intoUnion op)) row) read.symm

end PrefixMap
end Witnesses

section Roofs

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S K} {book : Catalogue.{m,0} Nat K}
  (written : OrderedUnion.Written book) (cof : Cofibrations) {X Y : Diagram.{m,m,m} K}
  (source : book.UnionRows C X) (target : book.UnionRows C Y)

abbrev Whole :=
  (spine : Span cof X Y) × Roof spine written.union source target

/-- Coherent certified roofs keep actual compatible apex rows and
    both compatible families of strict leg witnesses. -/
structure Pieces (spine : Span cof X Y) where
  rows : CoherentRows book C spine.carrier
  full : ∀ n, FullTarget (rows.atPrefix n) ((written.prefixDomains n).templates C) ∧
    (written.presentationAt n).RowsCompute (rows.atPrefix n)
  left : PrefixMap book rows.glue source spine.left
  right : PrefixMap book rows.glue target spine.right

abbrev Local := (spine : Span cof X Y) × Pieces written cof source target spine

def read (whole : Whole written cof source target) : Local written cof source target :=
  ⟨whole.1, ⟨CoherentRows.ofUnion whole.2.rows, (written.models_iff whole.2.rows).mp whole.2.full,
    PrefixMap.restrict whole.2.left, PrefixMap.restrict whole.2.right⟩⟩

def assemble (parts : Local written cof source target) : Whole written cof source target :=
  ⟨parts.1, ⟨parts.2.rows.glue, (written.glue_models_iff parts.2.rows).mpr parts.2.full,
    parts.2.left.assemble, parts.2.right.assemble⟩⟩

theorem assemble_read (whole : Whole written cof source target) :
    assemble written cof source target (read written cof source target whole) = whole := rfl

private theorem coherent_ext {V : Diagram.{m,m,m} K} {first next : CoherentRows book C V}
    (same : ∀ n, first.atPrefix n = next.atPrefix n) : first = next := by
  cases first
  cases next
  have exact := funext same
  cases exact
  rfl

private theorem pieces_ext {spine : Span cof X Y}
    {first next : Pieces written cof source target spine}
    (rows : first.rows = next.rows) (left : HEq first.left next.left) (right : HEq first.right next.right) :
    first = next := by
  cases first
  cases next
  cases rows
  cases left
  cases right
  rfl

theorem read_assemble (parts : Local written cof source target) :
    read written cof source target (assemble written cof source target parts) = parts := by
  rcases parts with ⟨spine,⟨rows,full,left,right⟩⟩
  have exactRows : CoherentRows.ofUnion rows.glue = rows :=
    coherent_ext (CoherentRows.restrict_glue rows)
  have exactLeft := PrefixMap.restrict_assemble left
  have exactRight := PrefixMap.restrict_assemble right
  exact congrArg (fun body : Pieces written cof source target spine =>
    (⟨spine,body⟩ : Local written cof source target))
    (pieces_ext written cof source target exactRows (heq_of_eq exactLeft) (heq_of_eq exactRight))


/-- A strict refinement preserves the two underlying maps and both
    literal row triangles of the roofs. -/
structure Refinement (first next : Whole written cof source target) where
  value : DiagramMap first.1.carrier next.1.carrier
  carries : DemandInterpretation.Map first.2.rows next.2.rows value
  left : composeMap value next.1.left = first.1.left
  right : composeMap value next.1.right = first.1.right
  leftRows : ∀ op row, next.2.left.row (op := op) (carries.row (op := op) row) = first.2.left.row (op := op) row
  rightRows : ∀ op row, next.2.right.row (op := op) (carries.row (op := op) row) = first.2.right.row (op := op) row

namespace Refinement

variable {written cof source target}

private def identityDiagram (carrier : Diagram.{m,m,m} K) : DiagramMap carrier carrier :=
  ⟨fun i => Map.identityMap (carrier.carrier i), fun _ _ => rfl⟩

def identity (roof : Whole written cof source target) : Refinement written cof source target roof roof :=
  ⟨identityDiagram roof.1.carrier, ⟨id, fun _ _ => rfl, fun _ => rfl⟩, rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

variable {a b c : Whole written cof source target}

def comp (first : Refinement written cof source target a b) (next : Refinement written cof source target b c) :
    Refinement written cof source target a c where
  value := composeMap first.value next.value
  carries := composeRows first.carries next.carries
  left := (congrArg (composeMap first.value) next.left).trans first.left
  right := (congrArg (composeMap first.value) next.right).trans first.right
  leftRows op row := (next.leftRows op (first.carries.row row)).trans (first.leftRows op row)
  rightRows op row := (next.rightRows op (first.carries.row row)).trans (first.rightRows op row)

end Refinement

/-- A compatible refinement carries actual row functions and the two
    exact triangles at every prefix, on a single diagram map. -/
structure PrefixRefinement (first next : Local written cof source target) where
  value : DiagramMap first.1.carrier next.1.carrier
  carries : PrefixMap book first.2.rows.glue next.2.rows.glue value
  left : composeMap value next.1.left = first.1.left
  right : composeMap value next.1.right = first.1.right
  leftRows : ∀ n op row, (next.2.left.mapAt n).row (op := op) ((carries.mapAt n).row (op := op) row) =
    (first.2.left.mapAt n).row (op := op) row
  rightRows : ∀ n op row, (next.2.right.mapAt n).row (op := op) ((carries.mapAt n).row (op := op) row) =
    (first.2.right.mapAt n).row (op := op) row

namespace PrefixRefinement

variable {written cof source target} {first next : Local written cof source target}

def assemble (move : PrefixRefinement written cof source target first next) :
    Refinement written cof source target (assemble written cof source target first) (assemble written cof source target next) where
  value := move.value
  carries := move.carries.assemble
  left := move.left
  right := move.right
  leftRows op row := move.leftRows (book.birth op) (book.atBirth op) row
  rightRows op row := move.rightRows (book.birth op) (book.atBirth op) row

def restrict (move : Refinement written cof source target
    (PrintedPrefixRoofs.assemble written cof source target first) (PrintedPrefixRoofs.assemble written cof source target next)) :
    PrefixRefinement written cof source target first next where
  value := move.value
  carries := PrefixMap.restrict move.carries
  left := move.left
  right := move.right
  leftRows n op row := by
    have before := congrArg (fun f => f.mapAt n) (PrefixMap.restrict_assemble first.2.left)
    have after := congrArg (fun f => f.mapAt n) (PrefixMap.restrict_assemble next.2.left)
    rw [← before, ← after]
    exact move.leftRows (book.intoUnion op) row
  rightRows n op row := by
    have before := congrArg (fun f => f.mapAt n) (PrefixMap.restrict_assemble first.2.right)
    have after := congrArg (fun f => f.mapAt n) (PrefixMap.restrict_assemble next.2.right)
    rw [← before, ← after]
    exact move.rightRows (book.intoUnion op) row

theorem assemble_restrict (move : Refinement written cof source target
    (PrintedPrefixRoofs.assemble written cof source target first) (PrintedPrefixRoofs.assemble written cof source target next)) :
    (restrict move).assemble = move := rfl

private theorem ext {one two : PrefixRefinement written cof source target first next}
    (same : one.value = two.value) (rows : HEq one.carries two.carries) : one = two := by
  cases one
  cases two
  cases same
  cases rows
  rfl

theorem restrict_assemble (move : PrefixRefinement written cof source target first next) :
    restrict move.assemble = move :=
  ext rfl (heq_of_eq (PrefixMap.restrict_assemble move.carries))

theorem assemble_injective {a b : PrefixRefinement written cof source target first next} (same : a.assemble = b.assemble) :
    a = b := by
  exact (restrict_assemble a).symm.trans ((congrArg restrict same).trans (restrict_assemble b))

end PrefixRefinement

def wholeCategory : SortCategory.{m+1,m} where
  Obj := Whole written cof source target
  Hom := Refinement written cof source target
  id := Refinement.identity
  thenDo := Refinement.comp
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def prefixCategory : SortCategory.{m+1,m} where
  Obj := Local written cof source target
  Hom := PrefixRefinement written cof source target
  id a := PrefixRefinement.restrict (Refinement.identity (assemble written cof source target a))
  thenDo first next := PrefixRefinement.restrict (Refinement.comp first.assemble next.assemble)
  id_then move := by
    apply PrefixRefinement.assemble_injective
    simp only [PrefixRefinement.assemble_restrict]
    rfl
  then_id move := by
    apply PrefixRefinement.assemble_injective
    simp only [PrefixRefinement.assemble_restrict]
    rfl
  assoc first next last := by
    apply PrefixRefinement.assemble_injective
    simp only [PrefixRefinement.assemble_restrict]
    rfl


section Transport

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}

private def transport {a b a' b' : D.Obj} (sameA : a = a') (sameB : b = b') (arrow : D.Hom a b) :
    D.Hom a' b' :=
  sameA ▸ sameB ▸ arrow

private theorem transport_id {a a' : D.Obj} (same : a = a') :
    transport (D := D) same same (D.id a) = D.id a' := by
  cases same
  rfl

private theorem transport_comp {a a' b b' c c' : D.Obj}
    (atA : a = a') (atB : b = b') (atC : c = c') (first : D.Hom a b) (next : D.Hom b c) :
    transport (D := D) atA atC (D.thenDo first next) =
      D.thenDo (transport (D := D) atA atB first) (transport (D := D) atB atC next) := by
  cases atA
  cases atB
  cases atC
  rfl

private theorem transport_inverse {a a' b b' : D.Obj} (atA : a = a') (atB : b = b') (arrow : D.Hom a b) :
    transport (D := D) atA.symm atB.symm (transport (D := D) atA atB arrow) = arrow := by
  cases atA
  cases atB
  rfl

private theorem map_transport (F : Functor D E) {a a' b b' : D.Obj}
    (atA : a = a') (atB : b = b') (arrow : D.Hom a b) :
    F.map (transport (D := D) atA atB arrow) =
      transport (D := E) (congrArg F.obj atA) (congrArg F.obj atB) (F.map arrow) := by
  cases atA
  cases atB
  rfl

private theorem functor_ext {F G : Functor D E} (same : F.obj = G.obj)
    (arrows : ∀ {a b} (arrow : D.Hom a b),
      transport (D := E) (congrFun same a) (congrFun same b) (F.map arrow) = G.map arrow) : F = G := by
  cases F
  cases G
  cases same
  refine Functor.ext rfl (heq_of_eq ?_)
  funext a b arrow
  exact arrows arrow

end Transport

set_option hygiene false in
local notation "Global" => wholeCategory written cof source target
set_option hygiene false in
local notation "LocalCat" => prefixCategory written cof source target
set_option hygiene false in
local notation "A(" a ")" => assemble written cof source target a
set_option hygiene false in
local notation "AR(" a ")" => assemble_read written cof source target a
set_option hygiene false in
local notation "RA(" a ")" => read_assemble written cof source target a

def assembleFunctor : Functor (LocalCat) (Global) where
  obj := assemble written cof source target
  map := PrefixRefinement.assemble
  map_id _ := PrefixRefinement.assemble_restrict _
  map_comp _ _ := PrefixRefinement.assemble_restrict _

def restrictFunctor : Functor (Global) (LocalCat) where
  obj := read written cof source target
  map {a b} arrow := PrefixRefinement.restrict
    (transport (D := (Global)) (AR(a)).symm (AR(b)).symm arrow)
  map_id a := congrArg PrefixRefinement.restrict (transport_id (D := (Global)) (AR(a)).symm)
  map_comp {a b c} first next := by
    apply PrefixRefinement.assemble_injective
    simp only [prefixCategory, PrefixRefinement.assemble_restrict]
    exact transport_comp (D := (Global)) (AR(a)).symm (AR(b)).symm (AR(c)).symm first next

theorem assemble_restrict_functor :
    (restrictFunctor written cof source target).comp (assembleFunctor written cof source target) = Nerve.identity (Global) := by
  refine functor_ext (funext (assemble_read written cof source target)) ?_
  intro a b arrow
  change transport (D := (Global)) (AR(a)) (AR(b))
    (PrefixRefinement.assemble (PrefixRefinement.restrict
      (transport (D := (Global)) (AR(a)).symm (AR(b)).symm arrow))) = arrow
  exact (congrArg (transport (D := (Global)) (AR(a)) (AR(b)))
    (PrefixRefinement.assemble_restrict _)).trans (transport_inverse (D := (Global)) _ _ arrow)

theorem restrict_assemble_functor :
    (assembleFunctor written cof source target).comp (restrictFunctor written cof source target) = Nerve.identity (LocalCat) := by
  refine functor_ext (funext (read_assemble written cof source target)) ?_
  intro a b arrow
  apply PrefixRefinement.assemble_injective
  let moving := (restrictFunctor written cof source target).map ((assembleFunctor written cof source target).map arrow)
  let forward := assembleFunctor written cof source target
  refine (map_transport forward (RA(a)) (RA(b)) moving).trans ?_
  change transport (D := (Global)) (AR(A(a))) (AR(A(b)))
    (PrefixRefinement.assemble (PrefixRefinement.restrict
      (transport (D := (Global)) (AR(A(a))).symm (AR(A(b))).symm arrow.assemble))) = arrow.assemble
  exact (congrArg (transport (D := (Global)) (AR(A(a))) (AR(A(b))))
    (PrefixRefinement.assemble_restrict _)).trans (transport_inverse (D := (Global)) _ _ arrow.assemble)

def restrictSimplex {n : Nat} (simplex : Nerve.Simplex (Global) n) : Nerve.Simplex (LocalCat) n :=
  Nerve.map (restrictFunctor written cof source target) simplex

def assembleSimplex {n : Nat} (simplex : Nerve.Simplex (LocalCat) n) : Nerve.Simplex (Global) n :=
  Nerve.map (assembleFunctor written cof source target) simplex

/-- The actual strict roof simplices are recovered in every ordinal
    degree, without passing to a quotient of refinements. -/
theorem simplex_roundtrip {n : Nat} (simplex : Nerve.Simplex (Global) n) :
    assembleSimplex written cof source target (restrictSimplex written cof source target simplex) = simplex :=
  congrArg (simplex.comp) (assemble_restrict_functor written cof source target)

theorem prefix_simplex_roundtrip {n : Nat} (simplex : Nerve.Simplex (LocalCat) n) :
    restrictSimplex written cof source target (assembleSimplex written cof source target simplex) = simplex :=
  congrArg (simplex.comp) (restrict_assemble_functor written cof source target)

theorem restrict_natural {n k : Nat} (simplex : Nerve.Simplex (Global) k) (map : Nerve.OrdinalMap n k) :
    restrictSimplex written cof source target (Nerve.restrict simplex map) =
      Nerve.restrict (restrictSimplex written cof source target simplex) map := rfl

theorem assemble_natural {n k : Nat} (simplex : Nerve.Simplex (LocalCat) k) (map : Nerve.OrdinalMap n k) :
    assembleSimplex written cof source target (Nerve.restrict simplex map) =
      Nerve.restrict (assembleSimplex written cof source target simplex) map := rfl

end Roofs


section IsomorphismLifts

variable {K : SortCategory.{m,m}} {X Y : Diagram.{m,m,m} K}

/-- An underlying diagram isomorphism gives the actual chosen
    cubical lift at every allowed face. -/
def leftLeg_of_inverse (cof : Cofibrations) (forward : DiagramMap X Y) (backward : DiagramMap Y X)
    (first : composeMap forward backward = NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.identity X)
    (next : composeMap backward forward = NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.identity Y) : LeftLeg cof forward :=
  fun i {_d} _ _ parameter boundary onCube =>
    ⟨(backward.component i).apply parameter,
      congrArg (fun map : DiagramMap Y Y => (map.component i).apply parameter) next,
      fun sub face => ((backward.component i).natural parameter sub).trans
        ((congrArg (backward.component i).apply (onCube sub face)).symm.trans
          (congrArg (fun map : DiagramMap X X => (map.component i).apply (boundary.value sub face)) first))⟩

end IsomorphismLifts

section Compiled

open PrintedUnion (catalogue written)
open PrintedUnionColimit (union carriers carrierComparison)
open PrintedFiniteCarrier (limitRows realizedColimit)

variable {Label Var Token Initial Fresh : Type m} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Initial] [DecidableEq Fresh]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  (start : State (Var := Var) (Token := Token) raw bounded laws C Initial)
  (blocks : ∀ n, Block Label Var Token Initial Fresh n)
  (accepted : ∀ n, (execute raw bounded laws C start blocks n).isSome)

set_option hygiene false in
local notation "Book" => catalogue raw bounded laws C start blocks accepted
set_option hygiene false in
local notation "Present" => written raw bounded laws C start blocks accepted

variable {X : Diagram.{m,m,m} ((raw.restore bounded).category laws)} (seed : (Book).AtRows C 0 X) (cof : Cofibrations)

set_option hygiene false in
local notation "Union" => union raw bounded laws C start blocks accepted seed
set_option hygiene false in
local notation "Points" => carriers raw bounded laws C start blocks accepted seed
set_option hygiene false in
local notation "Limit" => limitRows raw bounded laws C start blocks accepted seed
set_option hygiene false in
local notation "Compare" => carrierComparison raw bounded laws C start blocks accepted seed

noncomputable def compiled_lifting : LeftLeg cof (Compare) :=
  let exact := PrintedFiniteCarrier.carrier_isomorphism raw bounded laws C start blocks accepted seed
  let inverse := Classical.choose exact
  let witnesses := Classical.choose_spec exact
  leftLeg_of_inverse cof (Compare) inverse witnesses.1 witnesses.2

/-- The actual carrier comparison is a certified left leg of a whole
    roof, from canonical union rows to the stage-tagged colimit rows. -/
noncomputable def compiledRoof : Whole (Present) cof (Union).rows (Limit) :=
  let stageModel := realizedColimit raw bounded laws C start blocks accepted seed
  ⟨⟨(Points).colimit, (Compare), NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.identity (Points).colimit,
      compiled_lifting raw bounded laws C start blocks accepted seed cof⟩,
    ⟨Limit, ⟨stageModel.full, stageModel.computes⟩,
      stageModel.comparisonRows raw bounded laws C start blocks accepted seed,
      ⟨id, fun _ _ => rfl, fun _ => rfl⟩⟩⟩

/-- All strict simplices of the certified roofs between these actual
    compiled models compare with compatible finite-prefix simplices. -/
noncomputable def compiledRestriction : Functor (wholeCategory (Present) cof (Union).rows (Limit))
    (prefixCategory (Present) cof (Union).rows (Limit)) :=
  restrictFunctor (Present) cof (Union).rows (Limit)

noncomputable def compiledAssembly : Functor (prefixCategory (Present) cof (Union).rows (Limit))
    (wholeCategory (Present) cof (Union).rows (Limit)) :=
  assembleFunctor (Present) cof (Union).rows (Limit)

theorem compiled_comparison
    : (compiledRestriction raw bounded laws C start blocks accepted seed cof).comp
        (compiledAssembly raw bounded laws C start blocks accepted seed cof) =
      Nerve.identity (wholeCategory (Present) cof (Union).rows (Limit)) ∧
      (compiledAssembly raw bounded laws C start blocks accepted seed cof).comp
        (compiledRestriction raw bounded laws C start blocks accepted seed cof) =
      Nerve.identity (prefixCategory (Present) cof (Union).rows (Limit)) :=
  ⟨assemble_restrict_functor (Present) cof (Union).rows (Limit),
    restrict_assemble_functor (Present) cof (Union).rows (Limit)⟩

end Compiled

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedPrefixRoofs
