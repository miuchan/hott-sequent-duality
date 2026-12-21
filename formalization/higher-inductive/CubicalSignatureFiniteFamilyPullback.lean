import CubicalSignatureFiniteMarkedCoverCone

namespace NatCubical.Glue.Sections.SignatureFiniteFamilyPullback

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (HypercoverSystem)
open RoofLocalization (Inverse)
open SignatureFiniteMarkedCoverCone (right_marked)
open SignatureHypercoverSpanComposition (detect)

universe u v w

variable {D : SortCategory.{u,v}} (W : ∀ {A B : D.Obj}, D.Hom A B → Prop)

structure Numbering (I : Type w) where
  size : Nat
  decode : Fin size → I
  encode : I → Fin size
  decode_encode : ∀ i, decode (encode i) = i
  encode_decode : ∀ n, encode (decode n) = n

/-- Pull back a finite family of covers with different targets to
    the same base, retaining the strict universal property. -/
structure Family (base : D.Obj) {I : Type w} (sources targets : I → D.Obj)
    (route : ∀ i, D.Hom base (targets i)) (cover : ∀ i, D.Hom (sources i) (targets i)) where
  apex : D.Obj
  projection : D.Hom apex base
  marked : W projection
  branch : ∀ i, D.Hom apex (sources i)
  branch_marked : ∀ i, W (route i) → W (branch i)
  square : ∀ i, D.thenDo (branch i) (cover i) = D.thenDo projection (route i)
  lift : ∀ {T : D.Obj} (over : D.Hom T base) (values : ∀ i, D.Hom T (sources i)),
    (∀ i, D.thenDo (values i) (cover i) = D.thenDo over (route i)) → D.Hom T apex
  lift_projection : ∀ {T : D.Obj} (over : D.Hom T base) (values : ∀ i, D.Hom T (sources i)) (agree),
    D.thenDo (lift over values agree) projection = over
  lift_branch : ∀ {T : D.Obj} (over : D.Hom T base) (values : ∀ i, D.Hom T (sources i)) (agree) i,
    D.thenDo (lift over values agree) (branch i) = values i
  hom_ext : ∀ {T : D.Obj} {f g : D.Hom T apex}, D.thenDo f projection = D.thenDo g projection →
    (∀ i, D.thenDo f (branch i) = D.thenDo g (branch i)) → f = g

variable (system : HypercoverSystem (D := D) W)

def construct (base : D.Obj) : {n : Nat} → (sources targets : Fin n → D.Obj) →
    (route : ∀ i, D.Hom base (targets i)) → (cover : ∀ i, D.Hom (sources i) (targets i)) →
    (∀ i, W (cover i)) → Family W base sources targets route cover
  | 0, _, _, _, _, _ =>
    { apex := base
      projection := D.id base
      marked := system.identities base
      branch := fun i => Fin.elim0 i
      branch_marked := fun i => Fin.elim0 i
      square := fun i => Fin.elim0 i
      lift := fun over _ _ => over
      lift_projection := fun over _ _ => D.then_id over
      lift_branch := fun _ _ _ i => Fin.elim0 i
      hom_ext := fun {_ f g} agree _ => (D.then_id f).symm.trans (agree.trans (D.then_id g)) }
  | n+1, sources, targets, route, cover, marks => by
    let prior := construct base (fun i : Fin n => sources i.succ) (fun i => targets i.succ)
      (fun i => route i.succ) (fun i => cover i.succ) (fun i => marks i.succ)
    let chosen := system.baseChange (D.thenDo prior.projection (route 0)) (cover 0) (marks 0)
    let pull := chosen.val
    let extend {T : D.Obj} (over : D.Hom T base) (values : ∀ i, D.Hom T (sources i))
        (agree : ∀ i, D.thenDo (values i) (cover i) = D.thenDo over (route i)) :=
      prior.lift over (fun i => values i.succ) (fun i => agree i.succ)
    have agreesAtZero {T : D.Obj} (over : D.Hom T base) (values : ∀ i, D.Hom T (sources i))
        (agree : ∀ i, D.thenDo (values i) (cover i) = D.thenDo over (route i)) :
        D.thenDo (extend over values agree) (D.thenDo prior.projection (route 0)) =
          D.thenDo (values 0) (cover 0) := by
      rw [← D.assoc, prior.lift_projection]
      exact (agree 0).symm
    let lift {T : D.Obj} (over : D.Hom T base) (values : ∀ i, D.Hom T (sources i))
        (agree : ∀ i, D.thenDo (values i) (cover i) = D.thenDo over (route i)) :=
      pull.lift (extend over values agree) (values 0) (agreesAtZero over values agree)
    refine {
      apex := pull.apex
      projection := D.thenDo pull.left prior.projection
      marked := system.composition chosen.property prior.marked
      branch := Fin.cases pull.right (fun i => D.thenDo pull.left (prior.branch i))
      branch_marked := ?_
      square := ?_
      lift := @lift
      lift_projection := ?_
      lift_branch := ?_
      hom_ext := ?_ }
    · refine Fin.cases ?_ ?_
      · exact fun mark => right_marked W system (system.composition prior.marked mark) (marks 0)
      · exact fun i mark => system.composition chosen.property (prior.branch_marked i mark)
    · refine Fin.cases ?_ ?_
      · exact pull.square.symm.trans (D.assoc _ _ _).symm
      · intro i
        change D.thenDo (D.thenDo pull.left (prior.branch i)) (cover i.succ) =
          D.thenDo (D.thenDo pull.left prior.projection) (route i.succ)
        rw [D.assoc, prior.square i, ← D.assoc]
    · intro T over values agree
      change D.thenDo (lift over values agree) (D.thenDo pull.left prior.projection) = over
      rw [← D.assoc, pull.lift_left]
      exact prior.lift_projection _ _ _
    · intro T over values agree i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact pull.lift_right _ _ _
      · change D.thenDo (lift over values agree) (D.thenDo pull.left (prior.branch j)) = values j.succ
        rw [← D.assoc, pull.lift_left]
        exact prior.lift_branch _ _ _ j
    · intro T f g over branches
      apply detect pull
      · apply prior.hom_ext
        · simpa only [D.assoc] using over
        · intro i
          simpa only [D.assoc, Fin.cases_succ] using branches i.succ
      · exact branches 0

variable {I : Type w} (number : Numbering I) {base : D.Obj}
  {sources targets : I → D.Obj} {route : ∀ i, D.Hom base (targets i)}
  {cover : ∀ i, D.Hom (sources i) (targets i)}
  (raw : Family W base (sources ∘ number.decode) (targets ∘ number.decode)
    (fun i => route (number.decode i)) (fun i => cover (number.decode i)))

private def branchAt (i : I) : D.Hom raw.apex (sources i) :=
  number.decode_encode i ▸ raw.branch (number.encode i)

private theorem branch_transport {m n : Fin number.size} (same : m = n)
    (path : number.decode m = number.decode n) :
    (path ▸ raw.branch m : D.Hom raw.apex (sources (number.decode n))) = raw.branch n := by
  cases same
  rfl

private theorem branchAt_decode (n : Fin number.size) :
    branchAt W number raw (number.decode n) = raw.branch n :=
  branch_transport W number raw (number.encode_decode n) _

private theorem transport_property {a b : I} (same : a = b) {value : D.Hom raw.apex (sources a)}
    (H : ∀ i, D.Hom raw.apex (sources i) → Prop) (holds : H a value) :
    H b (same ▸ value) := by
  cases same
  exact holds

/-- Present the same pullback over its actual finite index type. -/
def indexed : Family W base sources targets route cover where
  apex := raw.apex
  projection := raw.projection
  marked := raw.marked
  branch := branchAt W number raw
  branch_marked i mark := by
    have oldMark : W (route (number.decode (number.encode i))) := by
      rw [number.decode_encode]
      exact mark
    exact transport_property W number raw (number.decode_encode i) (fun _ value => W value)
      (raw.branch_marked (number.encode i) oldMark)
  square i := transport_property W number raw (number.decode_encode i)
    (fun j value => D.thenDo value (cover j) = D.thenDo raw.projection (route j))
    (raw.square (number.encode i))
  lift over values agree := raw.lift over (fun i => values (number.decode i)) (fun i => agree (number.decode i))
  lift_projection over values agree := raw.lift_projection _ _ _
  lift_branch over values agree i := by
    let move := raw.lift over (fun j => values (number.decode j)) (fun j => agree (number.decode j))
    exact transport_property W number raw (number.decode_encode i)
      (fun j value => D.thenDo move value = values j)
      (raw.lift_branch over _ _ (number.encode i))
  hom_ext over branches := raw.hom_ext over fun i => by
    simpa only [branchAt_decode] using branches (number.decode i)

def alongNumbering (base : D.Obj) (sources targets : I → D.Obj)
    (route : ∀ i, D.Hom base (targets i)) (cover : ∀ i, D.Hom (sources i) (targets i))
    (marks : ∀ i, W (cover i)) : Family W base sources targets route cover :=
  indexed W number (construct W system base (sources ∘ number.decode) (targets ∘ number.decode)
    (fun i => route (number.decode i)) (fun i => cover (number.decode i)) (fun i => marks (number.decode i)))

section Invertible

variable (family : Family W base sources targets route cover)
  (inverses : ∀ i, Inverse (cover i))

/-- A family with invertible covers introduces no new data over the
    base. This gives exact charts on prescribed boundaries. -/
def projectionInverse : Inverse family.projection := by
  let wings (i : I) := D.thenDo (route i) (inverses i).inv
  have agrees (i : I) : D.thenDo (wings i) (cover i) = D.thenDo (D.id base) (route i) := by
    unfold wings
    rw [D.assoc, (inverses i).inv_forward, D.then_id, D.id_then]
  let sectionMap := family.lift (D.id base) wings agrees
  have section_law : D.thenDo sectionMap family.projection = D.id base :=
    family.lift_projection _ _ _
  refine ⟨sectionMap, ?_, section_law⟩
  apply family.hom_ext
  · rw [D.assoc, section_law, D.then_id, D.id_then]
  · intro i
    apply Inverse.cancel_right (inverses i)
    rw [D.id_then, D.assoc, family.square, D.assoc,
      ← D.assoc sectionMap family.projection, section_law, D.id_then]

end Invertible

end NatCubical.Glue.Sections.SignatureFiniteFamilyPullback
