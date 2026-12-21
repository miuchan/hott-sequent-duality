import CubicalSignatureAdaptiveRoofNerves

namespace NatCubical.Glue.Sections.SignatureQuillenDoubleNerve

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves

universe u v w x

variable {A : SortCategory.{u,v}} {B : SortCategory.{w,x}} (F : Functor A B)

/-- The simplex of the double resolution records the two original
    chains and the map from the last base vertex to the first source
    vertex under the functor. -/
structure Resolution (p q : Nat) where
  base : Nerve.Simplex B p
  source : Nerve.Simplex A q
  route : B.Hom (base.obj (Fin.last p)) (F.obj (source.obj 0))

section OrdinalEdges

variable {C : SortCategory.{u,v}} {p q r : Nat}

def edge (chain : Nerve.Simplex C p) {i j : Fin (p+1)} (order : i ≤ j) : C.Hom (chain.obj i) (chain.obj j) :=
  chain.map ⟨order⟩

theorem edge_id (chain : Nerve.Simplex C p) (i : Fin (p+1)) :
    edge chain (show i ≤ i from Nat.le_refl _) = C.id (chain.obj i) := chain.map_id i

theorem edge_comp (chain : Nerve.Simplex C p) {i j k : Fin (p+1)} (one : i ≤ j) (next : j ≤ k) :
    C.thenDo (edge chain one) (edge chain next) = edge chain (Nat.le_trans one next) :=
  (chain.map_comp ⟨one⟩ ⟨next⟩).symm

theorem edge_restrict (chain : Nerve.Simplex C p) (shape : Nerve.OrdinalMap q p)
    {i j : Fin (q+1)} (order : i ≤ j) : edge (Nerve.restrict chain shape) order = edge chain (shape.mono order) := rfl

def lastEdge (chain : Nerve.Simplex C p) (shape : Nerve.OrdinalMap q p) :
    C.Hom (chain.obj (shape.value (Fin.last q))) (chain.obj (Fin.last p)) :=
  edge chain (Nat.le_of_lt_succ (shape.value (Fin.last q)).isLt)

def firstEdge (chain : Nerve.Simplex C p) (shape : Nerve.OrdinalMap q p) :
    C.Hom (chain.obj 0) (chain.obj (shape.value 0)) :=
  edge chain (Nat.zero_le _)

theorem lastEdge_id (chain : Nerve.Simplex C p) :
    lastEdge chain (Nerve.OrdinalMap.identity p) = C.id (chain.obj (Fin.last p)) := edge_id chain _

theorem firstEdge_id (chain : Nerve.Simplex C p) :
    firstEdge chain (Nerve.OrdinalMap.identity p) = C.id (chain.obj 0) := edge_id chain _

theorem lastEdge_comp (chain : Nerve.Simplex C p) (one : Nerve.OrdinalMap q p) (next : Nerve.OrdinalMap r q) :
    C.thenDo (lastEdge (Nerve.restrict chain one) next) (lastEdge chain one) = lastEdge chain (next.comp one) :=
  edge_comp chain (one.mono (Nat.le_of_lt_succ (next.value (Fin.last r)).isLt)) (Nat.le_of_lt_succ (one.value (Fin.last q)).isLt)

theorem firstEdge_comp (chain : Nerve.Simplex C p) (one : Nerve.OrdinalMap q p) (next : Nerve.OrdinalMap r q) :
    C.thenDo (firstEdge chain one) (firstEdge (Nerve.restrict chain one) next) = firstEdge chain (next.comp one) :=
  edge_comp chain (Nat.zero_le (one.value 0).val) (one.mono (Nat.zero_le (next.value 0).val))

end OrdinalEdges

variable {F} {p q p' q' p'' q'' : Nat}

/-- Restrict the base chain by precomposing with the entire omitted
    terminal segment. Both signed vertices of that segment are fixed. -/
def restrictBase (simplex : Resolution F p q) (shape : Nerve.OrdinalMap p' p) : Resolution F p' q where
  base := Nerve.restrict simplex.base shape
  source := simplex.source
  route := B.thenDo (lastEdge simplex.base shape) simplex.route

/-- Restrict the source chain by postcomposing with the image of the
    entire omitted initial segment. -/
def restrictSource (simplex : Resolution F p q) (shape : Nerve.OrdinalMap q' q) : Resolution F p q' where
  base := simplex.base
  source := Nerve.restrict simplex.source shape
  route := B.thenDo simplex.route (F.map (firstEdge simplex.source shape))

theorem Resolution.ext {first next : Resolution F p q}
    (base : first.base = next.base) (source : first.source = next.source)
    (route : HEq first.route next.route) : first = next := by
  cases first
  cases next
  cases base
  cases source
  cases route
  rfl

theorem restrictBase_id (simplex : Resolution F p q) :
    restrictBase simplex (Nerve.OrdinalMap.identity p) = simplex :=
  Resolution.ext rfl rfl (heq_of_eq
    ((congrArg (B.thenDo · simplex.route) (lastEdge_id simplex.base)).trans (B.id_then _)))

theorem restrictSource_id (simplex : Resolution F p q) :
    restrictSource simplex (Nerve.OrdinalMap.identity q) = simplex :=
  Resolution.ext rfl rfl (heq_of_eq
    ((congrArg (B.thenDo simplex.route) ((congrArg F.map (firstEdge_id simplex.source)).trans (F.map_id _))).trans (B.then_id _)))

theorem restrictBase_comp (simplex : Resolution F p q) (one : Nerve.OrdinalMap p' p) (next : Nerve.OrdinalMap p'' p') :
    restrictBase (restrictBase simplex one) next = restrictBase simplex (next.comp one) :=
  Resolution.ext rfl rfl (heq_of_eq ((B.assoc _ _ _).symm.trans
    (congrArg (B.thenDo · simplex.route) (lastEdge_comp simplex.base one next))))

theorem restrictSource_comp (simplex : Resolution F p q) (one : Nerve.OrdinalMap q' q) (next : Nerve.OrdinalMap q'' q') :
    restrictSource (restrictSource simplex one) next = restrictSource simplex (next.comp one) :=
  Resolution.ext rfl rfl (heq_of_eq ((B.assoc _ _ _).trans
    (congrArg (B.thenDo simplex.route) ((F.map_comp _ _).symm.trans (congrArg F.map (firstEdge_comp simplex.source one next))))))

/-- Both ordinal substitutions act independently on the actual double
    simplex: only associativity of its common route is involved. -/
theorem restrict_commutes (simplex : Resolution F p q) (base : Nerve.OrdinalMap p' p)
    (source : Nerve.OrdinalMap q' q) :
    restrictSource (restrictBase simplex base) source = restrictBase (restrictSource simplex source) base :=
  Resolution.ext rfl rfl (heq_of_eq (B.assoc _ _ _))

/-- Restriction on the diagonal of the two original ordinal directions. -/
def restrictDiagonal (simplex : Resolution F p p) (shape : Nerve.OrdinalMap p' p) : Resolution F p' p' :=
  restrictSource (restrictBase simplex shape) shape

theorem restrictDiagonal_id (simplex : Resolution F p p) :
    restrictDiagonal simplex (Nerve.OrdinalMap.identity p) = simplex :=
  (restrictSource_id _).trans (restrictBase_id _)

theorem restrictDiagonal_comp (simplex : Resolution F p p) (one : Nerve.OrdinalMap p' p)
    (next : Nerve.OrdinalMap p'' p') :
    restrictDiagonal (restrictDiagonal simplex one) next = restrictDiagonal simplex (next.comp one) := by
  unfold restrictDiagonal
  rw [← restrict_commutes (restrictBase simplex one), restrictBase_comp, restrictSource_comp]

theorem base_reads (simplex : Resolution F p q) (base : Nerve.OrdinalMap p' p) (source : Nerve.OrdinalMap q' q) :
    (restrictSource (restrictBase simplex base) source).base = Nerve.restrict simplex.base base := rfl

theorem source_reads (simplex : Resolution F p q) (base : Nerve.OrdinalMap p' p) (source : Nerve.OrdinalMap q' q) :
    (restrictSource (restrictBase simplex base) source).source = Nerve.restrict simplex.source source := rfl

end NatCubical.Glue.Sections.SignatureQuillenDoubleNerve
