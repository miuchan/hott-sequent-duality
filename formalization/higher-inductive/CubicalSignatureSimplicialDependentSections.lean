import CubicalSignatureSimplicialHornFrobenius

namespace NatCubical.Glue.Sections.SignatureSimplicialDependentSections

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open SignatureSimplicialMappingObject (sample simplexMap sample_restrict)

universe u
noncomputable section

private abbrev simplex := SignatureBisimplicialSkeletalAttachment.representable.{u}

variable {A B C E T : Simplicial.{u}}

/-- Strict pointwise pullback with the original two coordinates. -/
def pullback (q : Simplicial.Map E B) (g : Simplicial.Map A B) : Simplicial.{u} where
  grade d := {coordinates : E.grade d × A.grade d // q.apply coordinates.1 = g.apply coordinates.2}
  restrict a point := ⟨(E.restrict a point.val.1, A.restrict a point.val.2),
    (q.natural a point.val.1).trans ((congrArg (B.restrict a) point.property).trans (g.natural a point.val.2).symm)⟩
  ident point := Subtype.ext (Prod.ext (E.ident point.val.1) (A.ident point.val.2))
  comp a b point := Subtype.ext (Prod.ext (E.comp a b point.val.1) (A.comp a b point.val.2))

def left (q : Simplicial.Map E B) (g : Simplicial.Map A B) : Simplicial.Map (pullback q g) E :=
  ⟨fun point => point.val.1, fun _ _ => rfl⟩

def right (q : Simplicial.Map E B) (g : Simplicial.Map A B) : Simplicial.Map (pullback q g) A :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

def pullMap (q : Simplicial.Map E B) {g : Simplicial.Map A B} {h : Simplicial.Map C B}
    (move : Simplicial.Map A C) (square : move.thenMap h = g) : Simplicial.Map (pullback q g) (pullback q h) :=
  ⟨fun point => ⟨(point.val.1, move.apply point.val.2), point.property.trans
    (congrArg (fun map : Simplicial.Map A B => map.apply point.val.2) square).symm⟩,
    fun a point => Subtype.ext (Prod.ext rfl (move.natural a point.val.2))⟩

def baseChangeKan (q : Simplicial.Map E B) (g : Simplicial.Map A B) (kan : SignatureSimplicialHorn.Kan q) :
    SignatureSimplicialHorn.Kan (right q g) := fun horn square => by
  let newSquare : Square (SignatureSimplicialHorn.inclusion horn) q :=
    ⟨square.top.thenMap (left q g), square.bottom.thenMap g,
      Simplicial.Map.ext fun point => (square.top.apply point).property.trans
        (congrArg g.apply (congrArg (fun map : Simplicial.Map (SignatureSimplicialHorn.domain horn) A => map.apply point) square.commutes))⟩
  let chosen := kan horn newSquare
  let assembled : Simplicial.Map (SignatureSimplicialHorn.simplex horn) (pullback q g) :=
    ⟨fun point => ⟨(chosen.map.apply point, square.bottom.apply point),
      congrArg (fun map : Simplicial.Map (SignatureSimplicialHorn.simplex horn) B => map.apply point) chosen.readsBottom⟩,
      fun a point => Subtype.ext (Prod.ext (chosen.map.natural a point) (square.bottom.natural a point))⟩
  exact ⟨assembled, Simplicial.Map.ext fun point => Subtype.ext (Prod.ext
    (congrArg (fun map : Simplicial.Map (SignatureSimplicialHorn.domain horn) E => map.apply point) chosen.readsTop)
    (congrArg (fun map : Simplicial.Map (SignatureSimplicialHorn.domain horn) A => map.apply point) square.commutes).symm), rfl⟩

variable (q : Simplicial.Map E B) (r : Simplicial.Map T E)

/-- A section on the actual pullback of the named representable simplex. -/
structure LocalSection {n : Nat} (b : B.grade n) where
  map : Simplicial.Map (pullback q (sample b)) T
  over : map.thenMap r = left q (sample b)

abbrev Grade (n : Nat) := Σ b : B.grade n, LocalSection q r b

/-- Local dependent sections agree if the base and every probe value agree. -/
theorem gradeExt {n : Nat} {x y : Grade q r n} (base : x.1 = y.1)
    (reads : ∀ {d : Nat} (e : E.grade d) (clock : OrdinalMap d n)
      (overX : q.apply e = B.restrict clock x.1) (overY : q.apply e = B.restrict clock y.1),
      x.2.map.apply ⟨(e, ⟨clock⟩), overX⟩ = y.2.map.apply ⟨(e, ⟨clock⟩), overY⟩) : x = y := by
  rcases x with ⟨x, first⟩
  rcases y with ⟨y, next⟩
  dsimp only at base
  subst y
  have maps : first.map = next.map := Simplicial.Map.ext fun ⟨⟨e, ⟨clock⟩⟩, over⟩ => reads e clock over over
  cases first
  cases next
  cases maps
  rfl

private def restrictSection {m n : Nat} (a : OrdinalMap m n) (point : Grade q r n) : Grade q r m where
  fst := B.restrict a point.1
  snd :=
    { map := (pullMap q (simplexMap a) (sample_restrict a point.1).symm).thenMap point.2.map
      over := congrArg (pullMap q (simplexMap a) (sample_restrict a point.1).symm).thenMap point.2.over }

/-- The dependent product as a presheaf of actual sections on pulled-back
    representable simplices. Exterior restriction precomposes that section. -/
def sections : Simplicial.{u} where
  grade := Grade q r
  restrict := restrictSection q r
  ident point := gradeExt q r (B.ident point.1) (fun _ _ _ _ => rfl)
  comp a b point := gradeExt q r (B.comp a b point.1) (fun _ _ _ _ => rfl)

def project : Simplicial.Map (sections q r) B := ⟨Sigma.fst, fun _ _ => rfl⟩

variable (g : Simplicial.Map A B)

private def sampleMove {n : Nat} (a : A.grade n) :
    Simplicial.Map (pullback q (sample (g.apply a))) (pullback q g) :=
  pullMap q (sample a) (Simplicial.Map.ext fun clock => g.natural clock.down a)

/-- Transpose a section on the literal pullback into the dependent product. -/
def transpose (map : Simplicial.Map (pullback q g) T) (reads : map.thenMap r = left q g) :
    Simplicial.Map A (sections q r) where
  apply a := ⟨g.apply a, ⟨(sampleMove q g a).thenMap map, congrArg (sampleMove q g a).thenMap reads⟩⟩
  natural a point := by
    apply gradeExt q r (g.natural a point)
    intro d e clock overX overY
    exact congrArg map.apply (Subtype.ext (Prod.ext rfl (A.comp clock a point)))

private def evaluationPoint {n : Nat} (a : Grade q r n) (e : E.grade n) (agrees : q.apply e = a.1) :
    (pullback q (sample a.1)).grade n :=
  ⟨(e, ⟨OrdinalMap.identity n⟩), agrees.trans (B.ident _).symm⟩

private theorem evaluationCongr {n : Nat} {a b : Grade q r n} (same : a = b) (e : E.grade n)
    (before : q.apply e = a.1) (after : q.apply e = b.1) :
    a.2.map.apply (evaluationPoint q r a e before) = b.2.map.apply (evaluationPoint q r b e after) := by
  cases same
  rfl

private theorem evaluateOver {n : Nat} (a : Grade q r n) (e : E.grade n) (agrees : q.apply e = a.1) :
    r.apply (a.2.map.apply (evaluationPoint q r a e agrees)) = e :=
  congrArg (fun map => map.apply (evaluationPoint q r a e agrees)) a.2.over

/-- Evaluate a dependent section at the actual generic simplex. -/
def evaluate (name : Simplicial.Map A (sections q r)) (over : name.thenMap (project q r) = g) :
    Simplicial.Map (pullback q g) T := by
  have belongs {n : Nat} (point : (pullback q g).grade n) : q.apply point.val.1 = (name.apply point.val.2).1 :=
    point.property.trans (congrArg (fun map : Simplicial.Map A B => map.apply point.val.2) over).symm
  let value {n : Nat} (point : (pullback q g).grade n) : T.grade n :=
    (name.apply point.val.2).2.map.apply (evaluationPoint q r (name.apply point.val.2) point.val.1 (belongs point))
  refine ⟨value, fun a point => ?_⟩
  let names := name.apply point.val.2
  let x := (pullback q g).restrict a point
  have reads : name.apply x.val.2 = restrictSection q r a names := name.natural a point.val.2
  have label : (name.apply x.val.2).1 = B.restrict a names.1 := congrArg Sigma.fst reads
  have available : q.apply x.val.1 = B.restrict a names.1 := (belongs x).trans label
  have named : value x = names.2.map.apply ⟨(x.val.1, ⟨a⟩), available⟩ :=
    evaluationCongr q r reads x.val.1 (belongs x) available
  exact named.trans (names.2.map.natural a (evaluationPoint q r names point.val.1 (belongs point)))

theorem evaluate_reads (name : Simplicial.Map A (sections q r)) (over : name.thenMap (project q r) = g) :
    (evaluate q r g name over).thenMap r = left q g :=
  Simplicial.Map.ext fun point => evaluateOver q r (name.apply point.val.2) point.val.1 _

theorem evaluate_transpose (map : Simplicial.Map (pullback q g) T) (reads : map.thenMap r = left q g) :
    evaluate q r g (transpose q r g map reads) rfl = map := by
  apply Simplicial.Map.ext
  intro n point
  change map.apply ⟨(point.val.1, A.restrict (OrdinalMap.identity n) point.val.2), _⟩ = map.apply point
  exact congrArg map.apply (Subtype.ext (Prod.ext rfl (A.ident point.val.2)))


/-- Evaluation at a restriction is exactly the original section's value at
    the corresponding ordinal map, with both original coordinate readings. -/
theorem evaluate_lookup (name : Simplicial.Map A (sections q r)) (over : name.thenMap (project q r) = g)
    {d n : Nat} (shape : OrdinalMap d n) (point : A.grade n) (value : E.grade d)
    (inPullback : q.apply value = g.apply (A.restrict shape point))
    (inChart : q.apply value = B.restrict shape (name.apply point).1) :
    (evaluate q r g name over).apply ⟨(value, A.restrict shape point), inPullback⟩ =
      (name.apply point).2.map.apply ⟨(value, ⟨shape⟩), inChart⟩ :=
  evaluationCongr q r (name.natural shape point) value _ inChart

/-- Transposing evaluation recovers the original name and every local section. -/
theorem transpose_evaluate (name : Simplicial.Map A (sections q r)) (over : name.thenMap (project q r) = g) :
    transpose q r g (evaluate q r g name over) (evaluate_reads q r g name over) = name := by
  apply Simplicial.Map.ext
  intro n point
  have base : g.apply point = (name.apply point).1 :=
    (congrArg (fun map : Simplicial.Map A B => map.apply point) over).symm
  apply gradeExt q r base
  intro d value shape actual named
  exact evaluate_lookup q r g name over shape point value (actual.trans (g.natural shape point).symm) named

open SignatureSimplicialHornFrobenius (inverseImage pullbackHornLifts)

/-- A dependent product of two Kan maps really has horn lifts. The middle
    lifting problem uses the original pullback of the original horn. -/
def sectionsKan (qKan : SignatureSimplicialHorn.Kan q) (rKan : SignatureSimplicialHorn.Kan r) :
    SignatureSimplicialHorn.Kan (project q r) := fun horn square => by
  let hornIn := SignatureSimplicialHorn.inclusion horn
  let old := SignatureSimplicialHorn.domain horn
  let whole := SignatureSimplicialHorn.simplex horn
  let point := square.bottom.apply ⟨OrdinalMap.identity horn.dim⟩
  let base : Simplicial.Map whole B := sample point
  have readsBase : base = square.bottom :=
    Simplicial.Map.ext fun coordinate => (square.bottom.natural coordinate.down ⟨OrdinalMap.identity horn.dim⟩).symm
  let oldBase : Simplicial.Map old B := hornIn.thenMap base
  have readsOld : square.top.thenMap (project q r) = oldBase :=
    square.commutes.trans (congrArg hornIn.thenMap readsBase.symm)
  let wall := inverseImage (right q base) (SignatureSimplicialHorn.subobject horn)
  let nameWall : Simplicial.Map wall.domain (pullback q oldBase) :=
    ⟨fun x => ⟨(x.val.val.1, ⟨x.val.val.2, x.property⟩), x.val.property⟩, fun _ _ => rfl⟩
  let evalWall := evaluate q r oldBase square.top readsOld
  let top := nameWall.thenMap evalWall
  have squareOnPullback : top.thenMap r = wall.include_.thenMap (left q base) :=
    congrArg nameWall.thenMap (evaluate_reads q r oldBase square.top readsOld)
  let lifted := pullbackHornLifts horn (right q base) (baseChangeKan q base qKan) r rKan
    ⟨top, left q base, squareOnPullback⟩
  let candidate := transpose q r base lifted.map lifted.readsBottom
  have topReads : hornIn.thenMap candidate = square.top := by
    apply Simplicial.Map.ext
    intro n x
    have over : base.apply x.val = (square.top.apply x).1 :=
      (congrArg (fun map : Simplicial.Map old B => map.apply x) readsOld).symm
    apply gradeExt q r over
    intro d value shape fromNew fromOld
    have inPullback : q.apply value = oldBase.apply (old.restrict shape x) :=
      fromNew.trans (base.natural shape x.val).symm
    let named : wall.domain.grade d := ⟨⟨(value, (old.restrict shape x).val), inPullback⟩, (old.restrict shape x).property⟩
    exact (congrArg (fun map : Simplicial.Map wall.domain T => map.apply named) lifted.readsTop).trans
      (evaluate_lookup q r oldBase square.top readsOld shape x value inPullback fromOld)
  exact ⟨candidate, topReads, readsBase⟩


theorem evaluate_equal {first next : Simplicial.Map A (sections q r)}
    (same : first = next) (firstOver : first.thenMap (project q r) = g) (nextOver : next.thenMap (project q r) = g) :
    evaluate q r g first firstOver = evaluate q r g next nextOver := by
  cases same
  rfl

theorem evaluate_precompose {D : Simplicial.{u}} (move : Simplicial.Map D A)
    (name : Simplicial.Map A (sections q r)) (over : name.thenMap (project q r) = g) :
    evaluate q r (move.thenMap g) (move.thenMap name) (congrArg move.thenMap over) =
      (pullMap q move rfl).thenMap (evaluate q r g name over) := rfl

/-- Pulling a map with the ordinary left lifting property against Kan maps
    back along a Kan map retains that same unrestricted left lifting property.
    No fibrancy condition is imposed on either codomain. -/
def pullbackLeftLifts (qKan : SignatureSimplicialHorn.Kan q)
    (unrestricted : ∀ {U V : Simplicial.{u}} (test : Simplicial.Map U V), SignatureSimplicialHorn.Kan test → Lifts g test)
    {U V : Simplicial.{u}} (test : Simplicial.Map U V) (testKan : SignatureSimplicialHorn.Kan test) : Lifts (left q g) test :=
  fun square => by
    let overMap := right test square.bottom
    let top : Simplicial.Map (pullback q g) (pullback test square.bottom) :=
      ⟨fun point => ⟨(square.top.apply point, point.val.1),
        congrArg (fun map : Simplicial.Map (pullback q g) V => map.apply point) square.commutes⟩,
        fun a point => Subtype.ext (Prod.ext (square.top.natural a point) rfl)⟩
    let name := transpose q overMap g top rfl
    let lifted := unrestricted (project q overMap) (sectionsKan q overMap qKan (baseChangeKan test square.bottom testKan))
      (⟨name, Simplicial.Map.identity B, rfl⟩ : Square g (project q overMap))
    let full := evaluate q overMap (Simplicial.Map.identity B) lifted.map lifted.readsBottom
    let identityPull : Simplicial.Map E (pullback q (Simplicial.Map.identity B)) :=
      ⟨fun point => ⟨(point, q.apply point), rfl⟩, fun a point => Subtype.ext (Prod.ext rfl (q.natural a point))⟩
    let inPullback := identityPull.thenMap full
    let liftedMap := inPullback.thenMap (left test square.bottom)
    have readsRight : inPullback.thenMap overMap = Simplicial.Map.identity E :=
      congrArg identityPull.thenMap (evaluate_reads q overMap (Simplicial.Map.identity B) lifted.map lifted.readsBottom)
    let intoIdentity : Simplicial.Map (pullback q g) (pullback q (Simplicial.Map.identity B)) :=
      pullMap q (g := g) (h := Simplicial.Map.identity B) g rfl
    have samePull : (left q g).thenMap identityPull = intoIdentity :=
      Simplicial.Map.ext fun point => Subtype.ext (Prod.ext rfl point.property)
    have named : intoIdentity.thenMap full = top := by
      refine (evaluate_precompose q overMap (Simplicial.Map.identity B) g lifted.map lifted.readsBottom).symm.trans ?_
      exact (evaluate_equal q overMap g lifted.readsTop (congrArg g.thenMap lifted.readsBottom) rfl).trans
        (evaluate_transpose q overMap g top rfl)
    refine ⟨liftedMap, ?_, ?_⟩
    · exact congrArg (fun map => map.thenMap (left test square.bottom))
        ((congrArg (·.thenMap full) samePull).trans named)
    · apply Simplicial.Map.ext
      intro d point
      exact (inPullback.apply point).property.trans
        (congrArg square.bottom.apply (congrArg (fun map => map.apply point) readsRight))

/-- In particular, the pullback of the actual left factor of horn completion
    retains the unrestricted left lifting property along every Kan map. -/
def hornUnitPullbackLifts {D : Simplicial.{u}} (original : Simplicial.Map A D)
    (q : Simplicial.Map E (SignatureSimplicialHornCompletion.replaced original)) (kan : SignatureSimplicialHorn.Kan q)
    {U V : Simplicial.{u}} (test : Simplicial.Map U V) (testKan : SignatureSimplicialHorn.Kan test) :
    Lifts (left q (SignatureSimplicialHornCompletion.left original)) test :=
  pullbackLeftLifts q (SignatureSimplicialHornCompletion.left original) kan
    (fun p lifts => SignatureSimplicialHornCompletion.left_lifts original p lifts) test testKan

end
end NatCubical.Glue.Sections.SignatureSimplicialDependentSections
