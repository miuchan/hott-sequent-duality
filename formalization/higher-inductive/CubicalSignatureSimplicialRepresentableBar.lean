import CubicalSignatureSimplicialDiagramMapping

namespace NatCubical.Glue.Sections.SignatureSimplicialRepresentableBar

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram)

universe u

variable {D C : SortCategory.{u,u}} (domains : Functor D C)

/-- The last vertex of the restricted chain has a canonical arrow to
    the last vertex of the original chain. -/
def toLast {m n : Nat} (a : Nerve.OrdinalMap m n) : (Nerve.ordinal n).Hom (a.value (Fin.last m)) (Fin.last n) :=
  ⟨Nat.le_of_lt_succ (a.value (Fin.last m)).isLt⟩

/-- A simplex is a chain of indexing objects and an arrow out of the
    last represented source. -/
def Simplex (Y : C.Obj) (n : Nat) := Σ chain : Nerve.Simplex D n, C.Hom (domains.obj (chain.obj (Fin.last n))) Y

/-- Restrict the chain and compose the final arrow with its remaining
    segment. This is the final-vertex form of simplicial replacement. -/
def restrict {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (x : Simplex domains Y n) : Simplex domains Y m :=
  ⟨Nerve.restrict x.1 a, C.thenDo (domains.map (x.1.map (toLast a))) x.2⟩

private theorem restrict_id {Y : C.Obj} {n : Nat} (x : Simplex domains Y n) :
    restrict domains (Nerve.OrdinalMap.identity n) x = x := by
  refine Sigma.ext (Nerve.restrict_id x.1) ?_
  apply heq_of_eq
  have tail : toLast (Nerve.OrdinalMap.identity n) = (Nerve.ordinal n).id (Fin.last n) := Subsingleton.elim _ _
  change C.thenDo (domains.map (x.1.map (toLast (Nerve.OrdinalMap.identity n)))) x.2 = x.2
  exact (congrArg (fun m => C.thenDo (domains.map (x.1.map m)) x.2) tail).trans
    ((congrArg (fun m => C.thenDo (domains.map m) x.2) (x.1.map_id (Fin.last n))).trans
      ((congrArg (fun m => C.thenDo m x.2) (domains.map_id _)).trans (C.id_then _)))

private theorem restrict_comp {Y : C.Obj} {l m n : Nat} (a : Nerve.OrdinalMap l m) (b : Nerve.OrdinalMap m n)
    (x : Simplex domains Y n) : restrict domains a (restrict domains b x) = restrict domains (a.comp b) x := by
  refine Sigma.ext (Nerve.restrict_comp x.1 b a) ?_
  apply heq_of_eq
  let first := x.1.map (b.functor.map (toLast a))
  let next := x.1.map (toLast b)
  have combined : D.thenDo first next = x.1.map (toLast (a.comp b)) :=
    (x.1.map_comp _ _).symm.trans (congrArg x.1.map (Subsingleton.elim _ _))
  change C.thenDo (domains.map first) (C.thenDo (domains.map next) x.2) = _
  exact (C.assoc _ _ _).symm.trans
    (congrArg (fun m => C.thenDo m x.2) ((domains.map_comp first next).symm.trans (congrArg domains.map combined)))

def space (Y : C.Obj) : Simplicial.{u} :=
  ⟨Simplex domains Y, restrict domains, restrict_id domains, restrict_comp domains⟩

/-- Change the last target without altering the indexing simplex. -/
def post {Y Z : C.Obj} (a : C.Hom Y Z) : Simplicial.Map (space domains Y) (space domains Z) where
  apply x := ⟨x.1, C.thenDo x.2 a⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (C.assoc _ _ _))

/-- The simplicial replacement is a strict diagram in its receiving
    object. -/
def diagram : Diagram.{u,u} C where
  obj := space domains
  map := post domains
  map_id _ := Simplicial.Map.ext fun x => Sigma.ext rfl (heq_of_eq (C.then_id x.2))
  map_comp _ _ := Simplicial.Map.ext fun _ => Sigma.ext rfl (heq_of_eq (C.assoc _ _ _).symm)

/-- The weight of the coherent limit consists of chains over each
    last target. The appended arrow may be arbitrary. -/
def sliceWeight (D : SortCategory.{u,u}) : Diagram.{u,u} D := diagram (Nerve.identity D)

/-- The simplicial replacement of a single representable is its
    ordinary covariant hom diagram placed discretely in every degree. -/
def representable (X : C.Obj) : Diagram.{u,u} C where
  obj Y := Simplicial.constant (C.Hom X Y)
  map a := ⟨fun f => C.thenDo f a, fun _ _ => rfl⟩
  map_id _ := Simplicial.Map.ext C.then_id
  map_comp _ _ := Simplicial.Map.ext (fun _ => (C.assoc _ _ _).symm)

end NatCubical.Glue.Sections.SignatureSimplicialRepresentableBar
