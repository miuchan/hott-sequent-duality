import SyntacticCwFHoTTRightSingletonContraction
import SyntacticCwFHoTTJudgmentalStableWeakDisplays

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open HoTTJudgments (weaken substitute_projection)
open HoTTJudgments.RightSingleton (fibre fibre_formed)

variable {X : TelescopeContext}

/-- The last declaration of the actual two-field right singleton. -/
def rightSingletonProof {Γ : TelescopeContext} (A : TypeAt Γ) (a : TermAt A) :
    TypeAt (extend A) :=
  ⟨fibre A.val a.val, fibre_formed A.property a.property⟩

/-- The one required local stability test is for the actual two-field
    right singleton with its original dependent proof declaration. -/
def RightSingletonProjectionWeak : Prop :=
  ∀ {Γ : TelescopeContext} (A : TypeAt Γ) (a : TermAt A),
    WeakUnderPullback (classOf (thenDo (project (rightSingletonProof A a)) (project A)))

namespace ContextualSourceStability

open PathExtension (TransportRule LeftDomain RightDomain BeforeProof proofType oldPath lowerMember upperMember source leftRead leftBase)

variable (P : ContextPath HoTTComprehension.contexts X) (B : TypeAt X)
  (transport : TransportRule P B)

private abbrev asType : TypeAt (extend (LeftDomain P B)) := RightDomain P B

private abbrev pathPrefix : Hom (extend (LeftDomain P B)) P.total := project (LeftDomain P B)

private theorem liftedFamily :
    RightDomain P B = pullType B (thenDo (pathPrefix P B) P.target) :=
  pullType_comp B P.target (pathPrefix P B)

/-- The center of the remaining right singleton is the actual
    transported newest member in the family at the old target. -/
def centre : TermAt (RightDomain P B) := by
  let lower := member (LeftDomain P B) (identity (extend (LeftDomain P B)))
  have lowerType : pullType (LeftDomain P B) (thenDo (identity (extend (LeftDomain P B))) (pathPrefix P B)) =
      pullType B (thenDo (pathPrefix P B) P.source) :=
    (congrArg (pullType (LeftDomain P B)) (contexts.id_then (pathPrefix P B))).trans
      (pullType_comp B P.source (pathPrefix P B))
  have lowerAt : HoTTJudgments.HasTerm (extend (LeftDomain P B)).written lower.val
      (pullType B (thenDo (pathPrefix P B) P.source)).val :=
    congrArg Subtype.val lowerType ▸ lower.property
  exact ⟨transport.term (pathPrefix P B) lower.val,
    congrArg Subtype.val (liftedFamily P B).symm ▸ transport.typed (pathPrefix P B) lowerAt⟩

/-- The original final proof field is literally the right singleton
    proof declaration over its original target-family field. -/
theorem proof_is_rightSingleton :
    proofType P B transport = rightSingletonProof (RightDomain P B) (centre P B transport) := by
  let prior := pathPrefix P B
  let projectRight := project (RightDomain P B)
  let targetFamily := pullType B (thenDo (oldPath P B) P.target)
  have familyRead : targetFamily.val = weaken (RightDomain P B).val := by
    have same : targetFamily = pullType (RightDomain P B) projectRight :=
      ((pullType_comp (pullType B P.target) prior projectRight).trans
        (pullType_comp B P.target (oldPath P B))).symm
    exact (congrArg Subtype.val same).trans (substitute_projection (RightDomain P B).val)
  have lowerRead : (transport.term prior (.var 0)).substitute projectRight.val =
      transport.term (oldPath P B) (lowerMember P B).val := transport.natural prior projectRight _
  have centreRead : transport.term (oldPath P B) (lowerMember P B).val =
      weaken (centre P B transport).val :=
    lowerRead.symm.trans (substitute_projection (centre P B transport).val)
  have lastRead : (upperMember P B).val = .var 0 := rfl
  apply Subtype.ext
  change HoTTRaw.identity targetFamily.val (transport.term (oldPath P B) (lowerMember P B).val) (upperMember P B).val =
    HoTTRaw.identity (weaken (RightDomain P B).val) (weaken (centre P B transport).val) (.var 0)
  exact (congrArg (fun t => HoTTRaw.identity t (transport.term (oldPath P B) (lowerMember P B).val) (upperMember P B).val) familyRead).trans
    ((congrArg (fun t => HoTTRaw.identity (weaken (RightDomain P B).val) t (upperMember P B).val) centreRead).trans
      (congrArg (HoTTRaw.identity (weaken (RightDomain P B).val) (weaken (centre P B transport).val)) lastRead))

/-- The last two actual fields project to the extended old path
    context containing the source member. -/
def finalProjection : Hom (extend (proofType P B transport)) (extend (LeftDomain P B)) :=
  thenDo (project (proofType P B transport)) (project (RightDomain P B))

private theorem source_member_read :
    leftRead P B = thenDo (project (RightDomain P B)) (comprehension.lift B P.source) := by
  let right := project (RightDomain P B)
  let lift := liftDisplay B P.source
  have last : (leftRead P B).val 0 = (thenDo right lift).val 0 := rfl
  have first : thenDo (leftRead P B) (project B) = thenDo (thenDo right lift) (project B) := by
    calc
      _ = leftBase P B := pair_project B _ _
      _ = thenDo right (thenDo (pathPrefix P B) P.source) := contexts.assoc right (pathPrefix P B) P.source
      _ = thenDo right (thenDo lift (project B)) := congrArg (thenDo right) (liftDisplay_project B P.source).symm
      _ = _ := (contexts.assoc right lift (project B)).symm
  have reads : leftRead P B = thenDo right lift := by
    apply Subtype.ext
    funext i
    exact Fin.cases last (fun older => congrArg (fun map : Hom (BeforeProof P B) X => map.val older) first) i
  exact reads.trans (congrArg (thenDo right) (liftDisplay_eq B P.source))

/-- The written source of the extended path is the original last-pair
    projection followed by a pullback of the previous path source. -/
theorem source_split :
    source P B transport = thenDo (finalProjection P B transport) (comprehension.lift B P.source) :=
  (congrArg (thenDo (project (proofType P B transport))) (source_member_read P B)).trans
    (contexts.assoc (project (proofType P B transport)) (project (RightDomain P B)) (comprehension.lift B P.source)).symm

private def finalDisplay : PresentedDisplay (classOf (finalProjection P B transport)) :=
  let total := extend (proofType P B transport)
  let tower : Telescope comprehension (extend (LeftDomain P B)) total :=
    @Telescope.snoc comprehension (extend (LeftDomain P B)) (BeforeProof P B)
      (@Telescope.snoc comprehension (extend (LeftDomain P B)) (extend (LeftDomain P B)) .empty (RightDomain P B))
      (proofType P B transport)
  have projectionRead : tower.projection = finalProjection P B transport :=
    congrArg (thenDo (project (proofType P B transport))) (contexts.then_id (project (RightDomain P B)))
  ⟨total, tower, category.id total, ⟨category.id total, category.id_then _, category.id_then _⟩,
    (category.id_then (classOf tower.projection)).trans (congrArg classOf projectionRead)⟩

private theorem finalStable (singletonStable : RightSingletonProjectionWeak) :
    WeakUnderPullback (classOf (finalProjection P B transport)) := by
  let A := RightDomain P B
  let c := centre P B transport
  have carry (F : TypeAt (extend A)) (same : F = rightSingletonProof A c) :
      WeakUnderPullback (classOf (thenDo (project F) (project A))) := by
    subst F
    exact singletonStable A c
  intro Z along square
  exact @carry (proofType P B transport) (proof_is_rightSingleton P B transport) Z along square

/-- One original typed declaration preserves universal weakness of the
    contextual source, with exactly its computed transport term. -/
theorem extendedStable (singletonStable : RightSingletonProjectionWeak)
    (displayed : PathSourceDisplay.Presentation P.source)
    (stable : WeakUnderPullback (classOf P.source)) :
    WeakUnderPullback (classOf (source P B transport)) := by
  let pullback := (projectionPullbackImage B P.source).pullback
  let pulled := swapPullback pullback
  have liftStable : WeakUnderPullback (classOf (comprehension.lift B P.source)) :=
    stable.reindex pulled
  have liftedDisplay : PresentedDisplay (classOf (comprehension.lift B P.source)) :=
    PresentedDisplay.ofWritten (displayed.pullAcrossExtension B)
  have result : WeakUnderPullback (comp (classOf (finalProjection P B transport))
      (classOf (comprehension.lift B P.source))) :=
    WeakUnderPullback.compose (finalDisplay P B transport) liftedDisplay
      (finalStable P B transport singletonStable) liftStable
  rw [source_split P B transport]
  exact fun {Z} => @result Z

private theorem identityStable (base : TelescopeContext) : WeakUnderPullback (category.id base) := by
  intro D along square
  let standard := identityPullback (D := category) along
  let compared := comparePullbacks square standard
  have read : compared.forward = square.left :=
    (category.then_id compared.forward).symm.trans compared.readsLeft
  exact read ▸ actualContextualPathObjects.weak_of_iso compared.inverse

/-- Induction over the original finite telescope. Neither the base
    context nor the base-change arrow is required to be a display. -/
theorem telescopeSourceStable (singletonStable : RightSingletonProjectionWeak)
    (base : TelescopeContext) : ∀ {Y : TelescopeContext} (tower : Telescope comprehension base Y),
    WeakUnderPullback (classOf (telescopeInduction base tower).path.source)
  | _, .empty => identityStable base
  | _, .snoc prior A =>
    let before := telescopeInduction base prior
    extendedStable before.path A (PathExtension.transportFromElimination before.path A before.eliminate)
      singletonStable (PathSourceDisplay.telescopeSource base prior) (telescopeSourceStable singletonStable base prior)

/-- At every written context, any substitution preserves weakness of
    the original source projection, given the local singleton case. -/
theorem contextualSourceStable (singletonStable : RightSingletonProjectionWeak) (Y : TelescopeContext) :
    WeakUnderPullback (contextualPath Y).source :=
  telescopeSourceStable singletonStable emptyContext (declarations Y.written Y.formed)

/-- This local test suffices for the actual Brown weak/display
    factorization of every judgmental substitution. -/
theorem incomingWeak (singletonStable : RightSingletonProjectionWeak) {Y : TelescopeContext} (f : Arrow X Y) :
    Weak (sourceMappingPath f).incoming :=
  (sourceMappingPath f).incoming_weak_of_source_stability (contextualSourceStable singletonStable Y)

end ContextualSourceStability
end SyntacticCwF.HoTTComprehension.Judgmental
