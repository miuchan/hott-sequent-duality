import SyntacticCwFHoTTJudgmentalContextualSourceStability
import SyntacticCwFHoTTJudgmentalSigmaSplit

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {B E F X Y : TelescopeContext}

/-- A retract of a weak map over the same base is weak. The section of
    the comparison need only return the original source. -/
theorem weak_of_retract_over {p : Arrow E B} {q : Arrow F B}
    (pack : Arrow E F) (unpack : Arrow F E) (reads : comp pack unpack = category.id E)
    (packOver : comp pack q = p) (unpackOver : comp unpack p = q) (weak : Weak q) : Weak p := by
  let target := homotopyCategory
  let mark := homotopyQuotient
  let e := mark.map pack
  let r := mark.map unpack
  let down := mark.map q
  let up := mark.map p
  obtain ⟨inverse⟩ := (weak_iff_iso q).mp weak
  have retractRead : target.thenDo e r = target.id E :=
    (mark.map_comp pack unpack).symm.trans ((congrArg mark.map reads).trans (mark.map_id E))
  have forward : target.thenDo e down = up := (mark.map_comp pack q).symm.trans (congrArg mark.map packOver)
  have backward : target.thenDo r up = down := (mark.map_comp unpack p).symm.trans (congrArg mark.map unpackOver)
  apply (weak_iff_iso p).mpr
  refine ⟨⟨target.thenDo inverse.inv r, ?_, ?_⟩⟩
  · change target.thenDo up (target.thenDo inverse.inv r) = target.id E
    let returnMap := target.thenDo inverse.inv r
    have first := congrArg (fun arrow => target.thenDo arrow returnMap) forward.symm
    have inner : target.thenDo down returnMap = r :=
      (target.assoc down inverse.inv r).symm.trans
        ((congrArg (fun arrow => target.thenDo arrow r) inverse.forward_inv).trans (target.id_then r))
    have middle := (target.assoc e down returnMap).trans (congrArg (target.thenDo e) inner)
    exact first.trans (middle.trans retractRead)
  · change target.thenDo (target.thenDo inverse.inv r) up = target.id B
    exact (target.assoc _ _ _).trans ((congrArg (target.thenDo inverse.inv) backward).trans inverse.inv_forward)

/-- Base change preserves a retraction over the base with its two
    original strict legs. -/
theorem WeakUnderPullback.retract {p : Arrow E B} {q : Arrow F B}
    (pack : Arrow E F) (unpack : Arrow F E) (reads : comp pack unpack = category.id E)
    (packOver : comp pack q = p) (unpackOver : comp unpack p = q)
    (display : PresentedDisplay q) (weak : WeakUnderPullback q) : WeakUnderPullback p := by
  intro Z along source
  let target := (display.pullback along).square
  have inSquare : comp source.left along = comp (comp source.right pack) q :=
    source.square.trans ((congrArg (comp source.right) packOver).symm.trans (category.assoc _ _ _).symm)
  have outSquare : comp target.left along = comp (comp target.right unpack) p :=
    target.square.trans ((congrArg (comp target.right) unpackOver).symm.trans (category.assoc _ _ _).symm)
  let into := target.lift source.left (comp source.right pack) inSquare
  let out := source.lift target.left (comp target.right unpack) outSquare
  have intoLeft : comp into target.left = source.left := target.lift_left _ _ _
  have intoRight : comp into target.right = comp source.right pack := target.lift_right _ _ _
  have outLeft : comp out source.left = target.left := source.lift_left _ _ _
  have outRight : comp out source.right = comp target.right unpack := source.lift_right _ _ _
  have back : comp into out = category.id source.apex := by
    have leftRead : comp (comp into out) source.left = source.left :=
      (category.assoc _ _ _).trans ((congrArg (comp into) outLeft).trans intoLeft)
    have rightRead : comp (comp into out) source.right = source.right :=
      (category.assoc _ _ _).trans ((congrArg (comp into) outRight).trans
        ((category.assoc _ _ _).symm.trans ((congrArg (fun arrow => comp arrow unpack) intoRight).trans
          ((category.assoc _ _ _).trans ((congrArg (comp source.right) reads).trans (category.then_id source.right))))))
    exact (source.unique _ _ source.square _ leftRead rightRead).trans
      (source.unique _ _ source.square _ (category.id_then _) (category.id_then _)).symm
  exact weak_of_retract_over into out back intoLeft outLeft (weak along target)

namespace RightSingleton

/-- The literal two-declaration right singleton is stably weak. The retract
    into its contractible sum uses dependent projection beta. -/
theorem twoFieldStable {Γ : TelescopeContext} (A : TypeAt Γ) (a : TermAt A) :
    WeakUnderPullback (classOf (thenDo (project (rightSingletonProof A a)) (project A))) := by
  let B := rightSingletonProof A a
  let S := family A a
  let tower : Telescope HoTTComprehension.comprehension Γ (extend S) :=
    @Telescope.snoc HoTTComprehension.comprehension Γ Γ .empty S
  have baseRead : tower.projection = project S := contexts.then_id (project S)
  have displayed : PresentedDisplay (classOf (project S)) :=
    ⟨extend S, tower, category.id (extend S),
      ⟨category.id (extend S), category.id_then _, category.id_then _⟩,
      (category.id_then (classOf tower.projection)).trans (congrArg classOf baseRead)⟩
  let pack := classOf (SigmaSplit.pack A B)
  let unpack := classOf (SigmaSplit.unpack A B)
  have packOver : comp pack (classOf (project S)) = classOf (SigmaSplit.oldBase A B) :=
    congrArg classOf (SigmaSplit.pack_over A B)
  have unpackOver : comp unpack (classOf (SigmaSplit.oldBase A B)) = classOf (project S) :=
    congrArg classOf (SigmaSplit.unpack_over A B)
  intro Z along square
  exact WeakUnderPullback.retract pack unpack (SigmaSplit.split A B) packOver unpackOver displayed
    (WeakUnderPullback.contractible S (contraction A a)) along square

end RightSingleton

/-- The actual source of any contextual path remains weak under arbitrary
    base change, by induction on the original finite telescope. -/
theorem contextualSource_weakUnderPullback (Y : TelescopeContext) : WeakUnderPullback (contextualPath Y).source :=
  ContextualSourceStability.contextualSourceStable (fun A a => RightSingleton.twoFieldStable A a) Y

/-- The original source-oriented mapping path has weak incoming leg for
    every quotient substitution, including maps without display presentations. -/
theorem sourceMappingPath_incoming_weak (f : Arrow X Y) : Weak (sourceMappingPath f).incoming :=
  (sourceMappingPath f).incoming_weak_of_source_stability (contextualSource_weakUnderPullback Y)

/-- The Brown weak-equivalence/display factorization on the actual
    judgmental category, with its strict original factorization equation. -/
theorem brownFactorization (f : Arrow X Y) :
    ∃ (M : TelescopeContext) (i : Arrow X M) (p : Arrow M Y),
      Weak i ∧ Nonempty (PresentedDisplay p) ∧ comp i p = f := by
  let chosen := sourceMappingPath f
  exact ⟨chosen.square.apex, chosen.incoming, comp chosen.square.right (contextualPath Y).target, sourceMappingPath_incoming_weak f,
    ⟨chosen.targetDisplay⟩, chosen.incoming_target⟩

end SyntacticCwF.HoTTComprehension.Judgmental
