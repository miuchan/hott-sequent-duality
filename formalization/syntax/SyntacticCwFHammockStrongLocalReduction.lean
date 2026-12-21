import SyntacticCwFHammockHorizontalDeletion
import CubicalSignatureSimplicialHomotopyCategory

namespace SyntacticCwF.Hammock.StrongLocalReduction

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory (Zigzag)
open HorizontalReplacement

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C)
  (setup : Setup M V.weak) (sweep : Sweep M setup)
  (X Y : C.Obj)

/-- The middle block undergoes an actual finite reduction path.
    Its backward slots carry the stronger marks. The surrounding
    words and all vertical arrows retain the ambient marking. -/
structure Block (n : Nat) where
  ingress : Column M n
  egress : Column M n
  preceding : Word (Column.marking M n) (Column.constant M n X) ingress
  old : Word (Column.marking M n) ingress egress
  shortened : Word (Column.marking M n) ingress egress
  following : Word (Column.marking M n) egress (Column.constant M n Y)
  reduces : Word.Steps old shortened
  stronger : strongBackwards M (V := V.weak) old

private abbrev restriction {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {A B : Column M n} (word : Word (Column.marking M n) A B) :=
  word.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)

private theorem strong_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    ∀ {A B : Column M n} (w : Word (Column.marking M n) A B) (_ : strongBackwards M (V := V.weak) w),
      strongBackwards M (V := V.weak) (restriction M shape w)
  | _, _, .nil _, _ => trivial
  | _, _, .cons .forward _ tail, strong => strong_restrict shape tail strong
  | _, _, .cons .backward _ tail, strong =>
    ⟨fun i => strong.1 (shape.value i), strong_restrict shape tail strong.2⟩

private def restrictBlock {m n : Nat} (shape : Nerve.OrdinalMap m n) (w : Block M V X Y n) : Block M V X Y m :=
  ⟨w.ingress.restrict shape, w.egress.restrict shape, restriction M shape w.preceding,
    restriction M shape w.old, restriction M shape w.shortened, restriction M shape w.following,
    w.reduces.lift (restriction M shape) (fun step => .single
      (step.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark))),
    strong_restrict M V shape w.old w.stronger⟩

private theorem blockExt {n : Nat} {a b : Block M V X Y n}
    (ingress : a.ingress = b.ingress) (egress : a.egress = b.egress)
    (preceding : HEq a.preceding b.preceding) (old : HEq a.old b.old)
    (shortened : HEq a.shortened b.shortened) (following : HEq a.following b.following) : a = b := by
  cases a
  cases b
  cases ingress
  cases egress
  cases preceding
  cases old
  cases shortened
  cases following
  rfl

private theorem restriction_comp {l m n : Nat} (first : Nerve.OrdinalMap l m) (next : Nerve.OrdinalMap m n)
    {A B : Column M n} (w : Word (Column.marking M n) A B) :
    restriction M first (restriction M next w) = restriction M (first.comp next) w :=
  Word.map_comp (Column.marking M m) (Column.marking M l) (Column.restrictFunctor M next) (Column.restrictFunctor M first)
    (fun _ mark => Column.restrict_marked next mark) (fun _ mark => Column.restrict_marked first mark) w

/-- The actual simplicial parameter object of these framed reduction
    paths, with two possibly moving input columns. -/
def blockSpace : Simplicial.{u} where
  grade n := Block M V X Y n
  restrict := restrictBlock M V X Y
  ident b := blockExt M V X Y rfl rfl (heq_of_eq (Word.map_identity b.preceding)) (heq_of_eq (Word.map_identity b.old))
    (heq_of_eq (Word.map_identity b.shortened)) (heq_of_eq (Word.map_identity b.following))
  comp first next b := blockExt M V X Y rfl rfl (heq_of_eq (restriction_comp M first next b.preceding))
    (heq_of_eq (restriction_comp M first next b.old)) (heq_of_eq (restriction_comp M first next b.shortened))
    (heq_of_eq (restriction_comp M first next b.following))

private def frame {n : Nat} (b : Block M V X Y n)
    (middle : Word (Column.marking M n) b.ingress b.egress) :
    (rawMappingSpace M X Y).grade n :=
  b.preceding.append (middle.append b.following)

private theorem frame_natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (b : Block M V X Y n)
    (middle : Word (Column.marking M n) b.ingress b.egress) :
    restriction M shape (frame M V X Y b middle) =
      frame M V X Y (restrictBlock M V X Y shape b) (restriction M shape middle) :=
  (Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) b.preceding (middle.append b.following)).trans
    (congrArg (restriction M shape b.preceding).append
      (Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ mark => Column.restrict_marked shape mark) middle b.following))

def oldWord : Simplicial.Map (blockSpace M V X Y) (rawMappingSpace M X Y) where
  apply b := frame M V X Y b b.old
  natural shape b := (frame_natural M V X Y shape b b.old).symm

def shortenedWord : Simplicial.Map (blockSpace M V X Y) (rawMappingSpace M X Y) where
  apply b := frame M V X Y b b.shortened
  natural shape b := (frame_natural M V X Y shape b b.shortened).symm

private def expandedFrame {n : Nat} (b : Block M V X Y n)
    (middle : Word (Column.marking M n) b.ingress b.egress) :
    (rawMappingSpace M X Y).grade n :=
  (expand M setup b.preceding).append (middle.append (expand M setup b.following))

private theorem expanded_natural {m n : Nat} (shape : Nerve.OrdinalMap m n) (b : Block M V X Y n)
    (middle : Word (Column.marking M n) b.ingress b.egress) :
    restriction M shape (expandedFrame M V setup X Y b middle) =
      expandedFrame M V setup X Y (restrictBlock M V X Y shape b) (restriction M shape middle) := by
  let F := Column.restrictFunctor M shape
  let W := Column.marking M m
  have out := Word.map_append W F (fun _ mark => Column.restrict_marked shape mark)
    (expand M setup b.preceding) (middle.append (expand M setup b.following))
  have inner := Word.map_append W F (fun _ mark => Column.restrict_marked shape mark) middle (expand M setup b.following)
  exact out.trans ((congrArg (fun v => v.append (restriction M shape (middle.append (expand M setup b.following))))
    (expand_restrict M setup shape b.preceding)).trans
      (congrArg (expand M setup (restrictBlock M V X Y shape b).preceding).append
        (inner.trans (congrArg (restriction M shape middle).append (expand_restrict M setup shape b.following)))))

private theorem frame_expansion {n : Nat} (b : Block M V X Y n) (middle : Word (Column.marking M n) b.ingress b.egress) :
    expand M setup (frame M V X Y b middle) = expandedFrame M V setup X Y b (expand M setup middle) :=
  (HorizontalDeletion.expand_append M V setup b.preceding (middle.append b.following)).trans
    (congrArg (expand M setup b.preceding).append (HorizontalDeletion.expand_append M V setup middle b.following))

private theorem frameStrong {n : Nat} (b : Block M V X Y n) {middle : Word (Column.marking M n) b.ingress b.egress}
    (known : strongBackwards M (V := V.weak) middle) :
    strongBackwards M (V := V.weak) (expandedFrame M V setup X Y b middle) :=
  append_strong M V _ _ (expands_strong M setup b.preceding)
    (append_strong M V _ _ known (expands_strong M setup b.following))

private theorem middleReduction {n : Nat} (b : Block M V X Y n)
    {first next : Word (Column.marking M n) b.ingress b.egress} (steps : Word.Steps first next) :
    Word.reduce (expandedFrame M V setup X Y b first) =
      Word.reduce (expandedFrame M V setup X Y b next) :=
  Word.reduce_eq_of_steps ((steps.append_right (expand M setup b.following)).append_left (expand M setup b.preceding))

private theorem middleEq {n : Nat} (b : Block M V X Y n)
    {first next : Word (Column.marking M n) b.ingress b.egress} (same : Word.reduce first = Word.reduce next) :
    Word.reduce (expandedFrame M V setup X Y b first) =
      Word.reduce (expandedFrame M V setup X Y b next) :=
  (middleReduction M V setup X Y b (Word.toReduced first)).trans
    ((congrArg (fun v : Word.Reduced (M := Column.marking M n) b.ingress b.egress => Word.reduce (expandedFrame M V setup X Y b v.val)) same).trans
      (middleReduction M V setup X Y b (Word.toReduced next)).symm)

private def baseline : Simplicial.Map (blockSpace M V X Y) (horizontalSubcomplex M V X Y).domain where
  apply b := ⟨Word.reduce (expandedFrame M V setup X Y b b.old),
    reduce_strong M V _ (frameStrong M V setup X Y b b.stronger)⟩
  natural shape b := Subtype.ext ((congrArg Word.reduce (expanded_natural M V setup X Y shape b b.old)).symm.trans
    (restrict_word M shape (expandedFrame M V setup X Y b b.old)).symm)

private def sweepOld : Simplicial.Homotopy (baseline M V setup X Y)
    ((oldWord M V X Y).thenMap (expandedIntoSubcomplex M V setup X Y)) where
  value b time := ⟨Word.reduce (expandedFrame M V setup X Y b (timedExpand M setup sweep time b.old)),
    reduce_strong M V _ (frameStrong M V setup X Y b (timedExpand_strong M V setup sweep time b.old b.stronger))⟩
  zero b := Subtype.ext (middleEq M V setup X Y b (timedExpand_zero M setup sweep b.old))
  one b := Subtype.ext ((congrArg (fun w => Word.reduce (expandedFrame M V setup X Y b w))
    (timedExpand_one M setup sweep b.old)).trans (congrArg Word.reduce (frame_expansion M V setup X Y b b.old)).symm)
  natural shape b time := Subtype.ext
    ((congrArg (fun w => Word.reduce (expandedFrame M V setup X Y (restrictBlock M V X Y shape b) w))
      (timedExpand_restrict M setup sweep time shape b.old)).symm.trans
      ((congrArg Word.reduce (expanded_natural M V setup X Y shape b (timedExpand M setup sweep time b.old))).symm.trans
        (restrict_word M shape (expandedFrame M V setup X Y b (timedExpand M setup sweep time b.old))).symm))

private def sweepShortened : Simplicial.Homotopy (baseline M V setup X Y)
    ((shortenedWord M V X Y).thenMap (expandedIntoSubcomplex M V setup X Y)) where
  value b time := ⟨Word.reduce (expandedFrame M V setup X Y b (timedExpand M setup sweep time b.shortened)),
    reduce_strong M V _ (frameStrong M V setup X Y b
      (timedExpand_strong M V setup sweep time b.shortened (path_strong M V b.reduces b.stronger)))⟩
  zero b := Subtype.ext ((middleEq M V setup X Y b (timedExpand_zero M setup sweep b.shortened)).trans
    (middleReduction M V setup X Y b b.reduces).symm)
  one b := Subtype.ext ((congrArg (fun w => Word.reduce (expandedFrame M V setup X Y b w))
    (timedExpand_one M setup sweep b.shortened)).trans
    (congrArg Word.reduce (frame_expansion M V setup X Y b b.shortened)).symm)
  natural shape b time := Subtype.ext
    ((congrArg (fun w => Word.reduce (expandedFrame M V setup X Y (restrictBlock M V X Y shape b) w))
      (timedExpand_restrict M setup sweep time shape b.shortened)).symm.trans
      ((congrArg Word.reduce (expanded_natural M V setup X Y shape b (timedExpand M setup sweep time b.shortened))).symm.trans
        (restrict_word M shape (expandedFrame M V setup X Y b (timedExpand M setup sweep time b.shortened))).symm))

include sweep in
/-- Horizontal expansion descends up to an explicit two-step
    simplicial homotopy across any finite local reduction path whose
    changed block has stronger backward marks. The unchanged
    prefix and continuation may have arbitrary ambient marks. -/
theorem expansionDescends :
    Zigzag ((oldWord M V X Y).thenMap (expandedIntoSubcomplex M V setup X Y))
      ((shortenedWord M V X Y).thenMap (expandedIntoSubcomplex M V setup X Y)) :=
  .trans (.backward (sweepOld M V setup sweep X Y)) (.forward (sweepShortened M V setup sweep X Y))

end
end SyntacticCwF.Hammock.StrongLocalReduction
