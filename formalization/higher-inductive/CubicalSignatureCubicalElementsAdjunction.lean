import CubicalSignatureCubicalSimplexCoordinates
import CubicalSignatureRepresentableSeedCubes

namespace NatCubical.Glue.Sections.SignatureCubicalElementsAdjunction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open SignatureCubicalElements (Substitution)
open SignatureCubicalSimplexCoordinates (Coordinates cubes read write write_read read_write read_map write_map)
open SignatureSimplicialRealization (Simplicial)

universe u
noncomputable section

abbrev elements (P : Context.{u}) := Simplicial.nerve (SignatureCubicalElements.category P)
abbrev elementMap {P Q : Context.{u}} (f : Map P Q) := Simplicial.nerveMap (SignatureCubicalElements.map f)

private abbrev Rep (d : Nat) : Context.{u} := cubeParameters.{u+1} d

private def precompose {d e : Nat} (sub : Substitution d e) : Map (Rep.{u} e) (Rep.{u} d) where
  apply x := ⟨sub.thenDo x.down⟩
  natural x rest := congrArg ULift.up (Substitution.assoc sub x.down (Quot.mk _ rest))

private theorem precompose_id (d : Nat) : precompose (Substitution.id d) = Map.identityMap (Rep d) :=
  Map.equal_of_apply_eq fun x => congrArg ULift.up (Substitution.id_then x.down)

private theorem precompose_comp {d e k : Nat} (a : Substitution d e) (b : Substitution e k) :
    precompose (a.thenDo b) = (precompose b).thenMap (precompose a) :=
  Map.equal_of_apply_eq fun x => congrArg ULift.up (Substitution.assoc a b x.down)

/-- The presheaf of maps from the actual nerves of representable cubes.
    Restrictions use the original quotiented cube substitutions. -/
def singular (S : Simplicial.{u+1}) : Context.{u} where
  At d := Simplicial.Map (elements (Rep d)) S
  restrict f sub := (elementMap (precompose (Quot.mk _ sub))).thenMap f
  identity {d} f := by
    have idReading : elementMap (precompose (Substitution.id d)) = Simplicial.Map.identity _ :=
      (congrArg elementMap (precompose_id d)).trans
        (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _))
    exact congrArg (·.thenMap f) idReading
  compose {d e k} f a b := congrArg (fun m => (elementMap m).thenMap f)
    (precompose_comp (Quot.mk _ a : Substitution d e) (Quot.mk _ b : Substitution e k)).symm
  congruent := fun {_ _} f {_ _} same =>
    congrArg (fun sub => (elementMap (precompose sub)).thenMap f) (Quot.sound same)

def singularMap {S T : Simplicial.{u+1}} (f : Simplicial.Map S T) : Map (singular S) (singular T) :=
  ⟨fun x => x.thenMap f, fun _ _ => rfl⟩

def cubeName {P : Context.{u}} {d : Nat} (value : P.At d) : Map (Rep.{u} d) P where
  apply sub := SignatureCubicalElements.restrict P value sub.down
  natural x sub := SignatureCubicalElements.restrict_comp P value x.down (Quot.mk _ sub)

private theorem cubeName_restrict {P : Context.{u}} {d e : Nat} (x : P.At d) (sub : Substitution d e) :
    cubeName (SignatureCubicalElements.restrict P x sub) = (precompose sub).thenMap (cubeName x) :=
  Map.equal_of_apply_eq fun y => SignatureCubicalElements.restrict_comp P x sub y.down

/-- Read a simplicial map over each literal generalized cube, keeping
    all its original cube substitution tests. -/
def transpose {P : Context.{u}} {S : Simplicial.{u+1}} (f : Simplicial.Map (elements P) S) :
    Map P (singular S) where
  apply x := (elementMap (cubeName x)).thenMap f
  natural {d e} x sub :=
    congrArg (fun m => (elementMap m).thenMap f) (cubeName_restrict x (Quot.mk _ sub : Substitution d e)).symm

private def initialArrow {n : Nat} (a : (Nerve.ordinal n).Obj) : (Nerve.ordinal n).Hom 0 a :=
  ⟨Nat.zero_le _⟩

private def reference {n : Nat} (shape : Nerve.Simplex cubes n) : (elements (Rep (shape.obj 0))).grade n :=
  write ⟨shape, ⟨Substitution.id (shape.obj 0)⟩⟩

private theorem reference_name {P : Context.{u}} {n : Nat} (data : Coordinates P n) :
    (elementMap (cubeName data.2)).apply (reference data.1) = write data :=
  (write_map (cubeName data.2) _).trans
    (congrArg write (congrArg (Sigma.mk data.1) (SignatureCubicalElements.restrict_id P data.2)))

private theorem reference_restrict {m n : Nat} (shape : Nerve.Simplex cubes n) (a : Nerve.OrdinalMap m n) :
    (elements (Rep (shape.obj 0))).restrict a (reference shape) =
      (elementMap (precompose (shape.map (initialArrow (a.value 0))))).apply (reference (Nerve.restrict shape a)) := by
  have leftShape : (read ((elements (Rep (shape.obj 0))).restrict a (reference shape))).1 = Nerve.restrict shape a :=
    rfl
  have leftValue : (read ((elements (Rep (shape.obj 0))).restrict a (reference shape))).2 =
      (⟨shape.map (initialArrow (a.value 0))⟩ : (Rep (shape.obj 0)).At (shape.obj (a.value 0))) := by
    change SignatureCubicalElements.restrict (Rep (shape.obj 0)) ⟨Substitution.id (shape.obj 0)⟩
      (shape.map (initialArrow (a.value 0))) = _
    have source : ∀ {e : Nat} (s : Substitution (shape.obj 0) e),
        SignatureCubicalElements.restrict (Rep (shape.obj 0)) ⟨Substitution.id (shape.obj 0)⟩ s =
          (⟨(Substitution.id (shape.obj 0)).thenDo s⟩ : (Rep (shape.obj 0)).At e) :=
      fun s => Quot.inductionOn s (fun _ => rfl)
    exact (source _).trans (congrArg ULift.up (Substitution.id_then _))
  have first :
      read ((elements (Rep (shape.obj 0))).restrict a (reference shape)) =
        ⟨Nerve.restrict shape a, ⟨shape.map (initialArrow (a.value 0))⟩⟩ :=
    Sigma.ext leftShape (heq_of_eq leftValue)
  have second :
      (elementMap (precompose (shape.map (initialArrow (a.value 0))))).apply (reference (Nerve.restrict shape a)) =
        write (⟨Nerve.restrict shape a, ⟨shape.map (initialArrow (a.value 0))⟩⟩ : Coordinates (Rep (shape.obj 0)) m) :=
    (write_map (precompose (shape.map (initialArrow (a.value 0)))) _).trans
      (congrArg write (congrArg (Sigma.mk (Nerve.restrict shape a)) (congrArg ULift.up (Substitution.then_id _))))
  exact (write_read _).symm.trans ((congrArg write first).trans second.symm)

/-- Realize a cubical family of simplicial maps by evaluating at the
    original first cube and its entire specified substitution chain. -/
def untranspose {P : Context.{u}} {S : Simplicial.{u+1}} (f : Map P (singular S)) :
    Simplicial.Map (elements P) S where
  apply x := (f.apply (read x).2).apply (reference (read x).1)
  natural a x := by
    let shape := (read x).1
    let sub := shape.map (initialArrow (a.value 0))
    have first :
        (read ((elements P).restrict a x)).2 = SignatureCubicalElements.restrict P (read x).2 sub :=
      (x.map (initialArrow (a.value 0))).reads.symm
    have maps : f.apply (SignatureCubicalElements.restrict P (read x).2 sub) =
        (elementMap (precompose sub)).thenMap (f.apply (read x).2) :=
      Quot.inductionOn sub (fun raw => (f.natural (read x).2 raw).symm)
    change (f.apply (read ((elements P).restrict a x)).2).apply (reference (Nerve.restrict shape a)) =
      S.restrict a ((f.apply (read x).2).apply (reference shape))
    exact (congrArg (fun m => (f.apply m).apply (reference (Nerve.restrict shape a))) first).trans
      ((congrArg (fun m => m.apply (reference (Nerve.restrict shape a))) maps).trans
        ((congrArg (f.apply (read x).2).apply (reference_restrict shape a).symm).trans
          ((f.apply (read x).2).natural a (reference shape))))

theorem untranspose_transpose {P : Context.{u}} {S : Simplicial.{u+1}} (f : Simplicial.Map (elements P) S) :
    untranspose (transpose f) = f :=
  Simplicial.Map.ext fun x => congrArg f.apply ((reference_name (read x)).trans (write_read x))

theorem transpose_untranspose {P : Context.{u}} {S : Simplicial.{u+1}} (f : Map P (singular S)) :
    transpose (untranspose f) = f := by
  apply Map.equal_of_apply_eq
  intro d x
  apply Simplicial.Map.ext
  intro n point
  let evaluate (data : Coordinates P n) := (f.apply data.2).apply (reference data.1)
  let shape := (read point).1
  let sub := (read point).2.down
  have maps : f.apply (SignatureCubicalElements.restrict P x sub) =
      (elementMap (precompose sub)).thenMap (f.apply x) :=
    Quot.inductionOn sub (fun raw => (f.natural x raw).symm)
  have reads : (elementMap (precompose sub)).apply (reference shape) = point := by
    have kept : (⟨sub⟩ : (Rep d).At (shape.obj 0)) = (read point).2 := rfl
    exact (write_map (precompose sub) _).trans
      ((congrArg write (congrArg (Sigma.mk shape) ((congrArg ULift.up (Substitution.then_id sub)).trans kept))).trans
        (write_read point))
  exact (congrArg evaluate (read_map (cubeName x) point)).trans
    ((congrArg (fun m => m.apply (reference shape)) maps).trans (congrArg (f.apply x).apply reads))

theorem transpose_source {P Q : Context.{u}} {S : Simplicial.{u+1}} (f : Map P Q)
    (g : Simplicial.Map (elements Q) S) :
    transpose ((elementMap f).thenMap g) = f.thenMap (transpose g) := by
  apply Map.equal_of_apply_eq
  intro d point
  have reads : (cubeName point).thenMap f = cubeName (f.apply point) :=
    Map.equal_of_apply_eq fun sub => (SignatureCubicalElements.map_restrict f point sub.down).symm
  exact congrArg (fun m => (elementMap m).thenMap g) reads

theorem transpose_target {P : Context.{u}} {S T : Simplicial.{u+1}} (f : Simplicial.Map (elements P) S)
    (g : Simplicial.Map S T) :
    transpose (f.thenMap g) = (transpose f).thenMap (singularMap g) :=
  rfl

theorem untranspose_source {P Q : Context.{u}} {S : Simplicial.{u+1}} (f : Map P Q) (g : Map Q (singular S)) :
    untranspose (f.thenMap g) = (elementMap f).thenMap (untranspose g) := by
  rw [← untranspose_transpose ((elementMap f).thenMap (untranspose g)), transpose_source, transpose_untranspose]

theorem untranspose_target {P : Context.{u}} {S T : Simplicial.{u+1}} (f : Map P (singular S))
    (g : Simplicial.Map S T) :
    untranspose (f.thenMap (singularMap g)) = (untranspose f).thenMap g := by
  rw [← untranspose_transpose ((untranspose f).thenMap g), transpose_target, transpose_untranspose]

end
end NatCubical.Glue.Sections.SignatureCubicalElementsAdjunction
