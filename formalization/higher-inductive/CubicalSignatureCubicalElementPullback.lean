import CubicalSignatureCubicalSimplexCoordinates
import CubicalSignatureSimplicialDependentSections

namespace NatCubical.Glue.Sections.SignatureCubicalElementPullback

open SignatureIdentityCompiler (Context)
open SignatureCubicalSimplexCoordinates (Coordinates read write revalue read_write write_read read_map)
open SignatureSimplicialRealization (Simplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u
noncomputable section

abbrev elements (P : Context.{u}) := Simplicial.nerve (SignatureCubicalElements.category P)
abbrev elementMap {P Q : Context.{u}} (f : Map P Q) := Simplicial.nerveMap (SignatureCubicalElements.map f)

variable {E A B : Context.{u}} (q : Map E B) (g : Map A B)

private abbrev CubicalCorner := q.pullback g
private abbrev SimplicialCorner := SignatureSimplicialDependentSections.pullback (elementMap q) (elementMap g)

def first : Simplicial.Map (elements (CubicalCorner q g)) (elements E) :=
  elementMap (q.pullbackForget g)

def second : Simplicial.Map (elements (CubicalCorner q g)) (elements A) :=
  elementMap (q.pullbackProjection g)

theorem square :
    (first q g).thenMap (elementMap q) = (second q g).thenMap (elementMap g) := by
  have reads : (q.pullbackForget g).thenMap q = (q.pullbackProjection g).thenMap g :=
    Map.equal_of_apply_eq fun p => p.property
  exact congrArg elementMap reads

private abbrev CoordinatesOver (n : Nat) :=
  { e : Coordinates E n × Coordinates A n // revalue q e.1 = revalue g e.2 }

private def pack {n : Nat} (x : Coordinates (CubicalCorner q g) n) : CoordinatesOver q g n :=
  ⟨(revalue (q.pullbackForget g) x, revalue (q.pullbackProjection g) x),
    congrArg (Sigma.mk x.1) x.2.property⟩

private def unpack {n : Nat} (data : CoordinatesOver q g n) : Coordinates (CubicalCorner q g) n := by
  rcases data with ⟨⟨⟨shape, e⟩, ⟨other, a⟩⟩, same⟩
  have chains : shape = other := congrArg Sigma.fst same
  cases chains
  exact ⟨shape, ⟨(a, e), eq_of_heq (Sigma.mk.inj same).2⟩⟩

private theorem unpack_pack {n : Nat} (data : Coordinates (CubicalCorner q g) n) :
    unpack q g (pack q g data) = data := by
  rcases data with ⟨_, ⟨⟨_, _⟩, _⟩⟩
  rfl

private theorem pack_unpack {n : Nat} (data : CoordinatesOver q g n) :
    pack q g (unpack q g data) = data := by
  rcases data with ⟨⟨⟨shape, e⟩, ⟨other, a⟩⟩, same⟩
  have chains : shape = other := congrArg Sigma.fst same
  cases chains
  rfl

/-- Combine the two simplex-wise pullback coordinates. Their common
    image determines the very same original cube-substitution chain. -/
def toPullback : Simplicial.Map (elements (CubicalCorner q g)) (SimplicialCorner q g) where
  apply x := ⟨((first q g).apply x, (second q g).apply x),
    congrArg (fun m => m.apply x) (square q g)⟩
  natural a x := Subtype.ext (Prod.ext ((first q g).natural a x) ((second q g).natural a x))

private def readCorner {n : Nat} (x : (SimplicialCorner q g).grade n) : CoordinatesOver q g n :=
  ⟨(read x.val.1, read x.val.2),
    (read_map q x.val.1).symm.trans ((congrArg read x.property).trans (read_map g x.val.2))⟩

private theorem read_toPullback {n : Nat} (x : (elements (CubicalCorner q g)).grade n) :
    readCorner q g ((toPullback q g).apply x) = pack q g (read x) :=
  Subtype.ext (Prod.ext (read_map (q.pullbackForget g) x) (read_map (q.pullbackProjection g) x))

private def fromPoint {n : Nat} (x : (SimplicialCorner q g).grade n) :
    (elements (CubicalCorner q g)).grade n :=
  write (unpack q g (readCorner q g x))

private theorem from_to {n : Nat} (x : (elements (CubicalCorner q g)).grade n) :
    fromPoint q g ((toPullback q g).apply x) = x :=
  (congrArg (fun data => write (unpack q g data)) (read_toPullback q g x)).trans
    ((congrArg write (unpack_pack q g (read x))).trans (write_read x))

private theorem to_from {n : Nat} (x : (SimplicialCorner q g).grade n) :
    (toPullback q g).apply (fromPoint q g x) = x := by
  have reads : readCorner q g ((toPullback q g).apply (fromPoint q g x)) = readCorner q g x :=
    (read_toPullback q g (fromPoint q g x)).trans
      ((congrArg (pack q g) (read_write (unpack q g (readCorner q g x)))).trans
        (pack_unpack q g (readCorner q g x)))
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (write_read _).symm.trans ((congrArg (fun a => write a.val.1) reads).trans (write_read _))
  · exact (write_read _).symm.trans ((congrArg (fun a => write a.val.2) reads).trans (write_read _))

private def fromPullback : Simplicial.Map (SimplicialCorner q g) (elements (CubicalCorner q g)) where
  apply := fromPoint q g
  natural a x := by
    let f := toPullback q g
    have same : f.apply (fromPoint q g ((SimplicialCorner q g).restrict a x)) =
        f.apply ((elements (CubicalCorner q g)).restrict a (fromPoint q g x)) :=
      (to_from q g _).trans ((congrArg ((SimplicialCorner q g).restrict a) (to_from q g x)).symm.trans
        (f.natural a (fromPoint q g x)))
    exact (from_to q g _).symm.trans ((congrArg (fromPoint q g) same).trans (from_to q g _))

/-- The actual nerve of cubical elements preserves arbitrary strict
    pullbacks, with the two literal projections. -/
def comparison : Inverse (E := Simplicial.category) (toPullback q g) :=
  ⟨fromPullback q g, Simplicial.Map.ext (from_to q g), Simplicial.Map.ext (to_from q g)⟩

end
end NatCubical.Glue.Sections.SignatureCubicalElementPullback
