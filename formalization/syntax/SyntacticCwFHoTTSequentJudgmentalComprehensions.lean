import SyntacticCwFHoTTSequentJudgmentalContexts
import SyntacticCwFHoTTJudgmentalComprehension

namespace SyntacticCwF.HoTTSequent.JudgmentalComprehensions

open HoTTComprehension
open HoTTComprehension.Judgmental (Arrow Family Judgment)
open JudgmentalContexts (TuplePresentation)
open HoTTRaw (Sub)

/-- A written presentation with an actual operation of substituting a
    written tuple into its term class. Readback is a bijection onto the
    shared typed judgmental classes. -/
structure Presentation where
  tuples : TuplePresentation
  Entry : TelescopeContext → Type
  family : ∀ {Γ}, Entry Γ → Family Γ
  read : ∀ {Γ}, Entry Γ → Judgment Γ
  read_family : ∀ {Γ} (entry : Entry Γ), HoTTComprehension.Judgmental.familyOf (read entry) = family entry
  read_injective : ∀ Γ, Function.Injective (@read Γ)
  read_surjective : ∀ Γ, Function.Surjective (@read Γ)
  substitute : ∀ {Γ Δ : TelescopeContext} {f : Sub Γ.size Δ.size}, Entry Γ → tuples.Derives Δ Γ f → Entry Δ
  read_substitute : ∀ {Γ Δ : TelescopeContext} {f : Sub Γ.size Δ.size} (entry : Entry Γ) (map : tuples.Derives Δ Γ f),
    read (substitute entry map) = HoTTComprehension.Judgmental.pullJudgment (read entry)
      (HoTTComprehension.Judgmental.classOf ⟨f, tuples.typed map⟩)

namespace Presentation

open HoTTComprehension.Judgmental (classOf class_eq_iff familyOf)
open HoTTComprehension

variable (S : Presentation) {Γ Δ X : TelescopeContext}

abbrev Member (A : Family Γ) := { entry : S.Entry Γ // S.family entry = A }

noncomputable def write (entry : Judgment Γ) : S.Entry Γ :=
  Classical.choose (S.read_surjective Γ entry)

@[simp] theorem write_reads (entry : Judgment Γ) : S.read (S.write entry) = entry :=
  Classical.choose_spec (S.read_surjective Γ entry)

@[simp] theorem read_writes (entry : S.Entry Γ) : S.write (S.read entry) = entry :=
  S.read_injective Γ (S.write_reads (S.read entry))

def readMember {A : Family Γ} (entry : S.Member A) : Judgmental.Member A :=
  ⟨S.read entry.val, (S.read_family entry.val).trans entry.property⟩

noncomputable def writeMember {A : Family Γ} (entry : Judgmental.Member A) : S.Member A :=
  ⟨S.write entry.val, (S.read_family (S.write entry.val)).symm.trans
    ((congrArg familyOf (S.write_reads entry.val)).trans entry.property)⟩

@[simp] theorem writeMember_reads {A : Family Γ} (entry : Judgmental.Member A) :
    S.readMember (S.writeMember entry) = entry :=
  Subtype.ext (S.write_reads entry.val)

@[simp] theorem readMember_writes {A : Family Γ} (entry : S.Member A) :
    S.writeMember (S.readMember entry) = entry :=
  Subtype.ext (S.read_writes entry.val)

theorem member_read_injective {A B : Family Γ} {first : S.Member A} {next : S.Member B}
    (family : A = B) (value : S.read first.val = S.read next.val) : HEq first next := by
  cases family
  exact heq_of_eq (Subtype.ext (S.read_injective Γ value))

def pullFamily (A : Family Γ) (f : S.tuples.Map Δ Γ) : Family Δ :=
  Judgmental.pullFamily A (S.tuples.read f)

/-- Substitution in the comprehension is the quotient of the actual
    operation on the term class and the written substitution tree. -/
def pullEntry (f : S.tuples.Map Δ Γ) (entry : S.Entry Γ) : S.Entry Δ :=
  Quotient.liftOn f (fun tree => S.substitute entry tree.2) (fun first next same => by
    have reads : classOf (S.tuples.checked first) = classOf (S.tuples.checked next) :=
      class_eq_iff.mpr ((S.tuples.exact_coordinates first.2 next.2).mp same)
    apply S.read_injective Δ
    exact (S.read_substitute entry first.2).trans
      ((congrArg (Judgmental.pullJudgment (S.read entry)) reads).trans (S.read_substitute entry next.2).symm))

@[simp] theorem pullEntry_tuple (tuple : S.tuples.Tuple Δ Γ) (entry : S.Entry Γ) :
    S.pullEntry (S.tuples.tupleClass tuple) entry = S.substitute entry tuple.2 := rfl

theorem pullEntry_reads (f : S.tuples.Map Δ Γ) (entry : S.Entry Γ) :
    S.read (S.pullEntry f entry) = Judgmental.pullJudgment (S.read entry) (S.tuples.read f) :=
  Quotient.inductionOn f (fun tuple => S.read_substitute entry tuple.2)

def pullMember (f : S.tuples.Map Δ Γ) {A : Family Γ} (entry : S.Member A) : S.Member (S.pullFamily A f) :=
  ⟨S.pullEntry f entry.val, (S.read_family (S.pullEntry f entry.val)).symm.trans
    ((congrArg familyOf (S.pullEntry_reads f entry.val)).trans
      ((Judgmental.familyOf_pull (S.read entry.val) (S.tuples.read f)).trans
        (congrArg (fun B => Judgmental.pullFamily B (S.tuples.read f)) (S.readMember entry).property)))⟩

theorem pullMember_reads (f : S.tuples.Map Δ Γ) {A : Family Γ} (entry : S.Member A) :
    S.readMember (S.pullMember f entry) = Judgmental.pullMember (S.tuples.read f) (S.readMember entry) :=
  Subtype.ext (S.pullEntry_reads f entry.val)

theorem pullFamily_identity (A : Family Γ) : S.pullFamily A (S.tuples.category.id Γ) = A :=
  Judgmental.pullFamily_identity A

theorem pullFamily_comp (A : Family Γ) (f : S.tuples.Map Δ Γ) (g : S.tuples.Map X Δ) :
    S.pullFamily (S.pullFamily A f) g = S.pullFamily A (S.tuples.composeMap g f) :=
  (Judgmental.pullFamily_comp A (S.tuples.read f) (S.tuples.read g)).trans
    (congrArg (Judgmental.pullFamily A) (S.tuples.read_compose g f).symm)

noncomputable def project (A : Family Γ) : S.tuples.Map (Judgmental.extension A) Γ :=
  S.tuples.write (Judgmental.projection A)

@[simp] theorem project_reads (A : Family Γ) :
    S.tuples.read (S.project A) = Judgmental.projection A :=
  S.tuples.read_write (Judgmental.projection A)

private theorem project_comp_reads (A : Family Γ) (f : S.tuples.Map Δ (Judgmental.extension A)) :
    S.tuples.read (S.tuples.composeMap f (S.project A)) =
      Judgmental.comp (S.tuples.read f) (Judgmental.projection A) :=
  (S.tuples.read_compose f (S.project A)).trans (congrArg (Judgmental.comp (S.tuples.read f)) (S.project_reads A))

noncomputable def member (A : Family Γ) (f : S.tuples.Map Δ (Judgmental.extension A)) :
    S.Member (S.pullFamily A (S.tuples.composeMap f (S.project A))) :=
  let checked := Judgmental.readMember A (S.tuples.read f)
  S.writeMember ⟨checked.val, checked.property.trans (congrArg (Judgmental.pullFamily A) (S.project_comp_reads A f).symm)⟩

theorem member_reads (A : Family Γ) (f : S.tuples.Map Δ (Judgmental.extension A)) :
    S.read (S.member A f).val = (Judgmental.readMember A (S.tuples.read f)).val :=
  S.write_reads _

noncomputable def pair (A : Family Γ) (f : S.tuples.Map Δ Γ) (entry : S.Member (S.pullFamily A f)) :
    S.tuples.Map Δ (Judgmental.extension A) :=
  S.tuples.write (Judgmental.nameMember A (S.tuples.read f) (S.readMember entry))

theorem pair_reads (A : Family Γ) (f : S.tuples.Map Δ Γ) (entry : S.Member (S.pullFamily A f)) :
    S.tuples.read (S.pair A f entry) = Judgmental.nameMember A (S.tuples.read f) (S.readMember entry) :=
  S.tuples.read_write _

theorem pair_project (A : Family Γ) (f : S.tuples.Map Δ Γ) (entry : S.Member (S.pullFamily A f)) :
    S.tuples.composeMap (S.pair A f entry) (S.project A) = f :=
  S.tuples.read_injective ((S.project_comp_reads A (S.pair A f entry)).trans
    ((congrArg (fun map => Judgmental.comp map (Judgmental.projection A)) (S.pair_reads A f entry)).trans
      (Judgmental.nameMember_projection A _ _)))

private theorem memberValue {A B : Family Δ} {left : Judgmental.Member A} {right : Judgmental.Member B}
    (family : A = B) (same : HEq left right) : left.val = right.val := by
  cases family
  exact congrArg Subtype.val (eq_of_heq same)

private theorem nameMember_congr {A : Family Γ} {f g : Arrow Δ Γ} (base : f = g)
    {a : Judgmental.Member (Judgmental.pullFamily A f)} {b : Judgmental.Member (Judgmental.pullFamily A g)}
    (same : a.val = b.val) : Judgmental.nameMember A f a = Judgmental.nameMember A g b := by
  cases base
  exact congrArg (Judgmental.nameMember A f) (Subtype.ext same)

theorem pair_member (A : Family Γ) (f : S.tuples.Map Δ Γ) (entry : S.Member (S.pullFamily A f)) :
    HEq (S.member A (S.pair A f entry)) entry := by
  have family := congrArg (S.pullFamily A) (S.pair_project A f entry)
  have read := (S.member_reads A (S.pair A f entry)).trans
    (congrArg (fun map => (Judgmental.readMember A map).val) (S.pair_reads A f entry))
  have value := memberValue
    (congrArg (Judgmental.pullFamily A) (Judgmental.nameMember_projection A (S.tuples.read f) (S.readMember entry)))
    (Judgmental.nameMember_readback A (S.tuples.read f) (S.readMember entry))
  exact S.member_read_injective family (read.trans value)

theorem member_pair (A : Family Γ) (f : S.tuples.Map Δ (Judgmental.extension A)) :
    S.pair A (S.tuples.composeMap f (S.project A)) (S.member A f) = f := by
  apply S.tuples.read_injective
  refine (S.pair_reads A _ _).trans ?_
  have compare := nameMember_congr (S.project_comp_reads A f)
    (a := S.readMember (S.member A f)) (b := Judgmental.readMember A (S.tuples.read f)) (S.member_reads A f)
  exact compare.trans (Judgmental.readMember_pairing A (S.tuples.read f))

theorem member_pull (A : Family Γ) (f : S.tuples.Map Δ (Judgmental.extension A)) (g : S.tuples.Map X Δ) :
    HEq (S.member A (S.tuples.composeMap g f)) (S.pullMember g (S.member A f)) := by
  have family :
      S.pullFamily A (S.tuples.composeMap (S.tuples.composeMap g f) (S.project A)) =
        S.pullFamily (S.pullFamily A (S.tuples.composeMap f (S.project A))) g :=
    (congrArg (S.pullFamily A) (S.tuples.category.assoc g f (S.project A))).trans (S.pullFamily_comp A _ g).symm
  have first := (S.member_reads A (S.tuples.composeMap g f)).trans
    (congrArg (fun map => (Judgmental.readMember A map).val) (S.tuples.read_compose g f))
  let j := S.tuples.read f
  let k := S.tuples.read g
  let p := Judgmental.projection A
  have intermediate := memberValue
    ((congrArg (Judgmental.pullFamily A) (Judgmental.category.assoc k j p)).trans
      (Judgmental.pullFamily_comp A (Judgmental.comp j p) k).symm)
    (Judgmental.readMember_pull A j k)
  have final := (S.pullEntry_reads g (S.member A f).val).trans
    (congrArg (fun entry => Judgmental.pullJudgment entry k) (S.member_reads A f))
  exact S.member_read_injective family (first.trans (intermediate.trans final.symm))

/-- The original computed term classes form a split comprehension over
    the original computed substitution classes. -/
noncomputable def comprehension : Comprehension where
  contexts := S.tuples.category
  Ty := Family
  Tm := S.Member
  pullTy := S.pullFamily
  pullTm := fun f entry => S.pullMember f entry
  pullTy_identity := S.pullFamily_identity
  pullTy_comp := S.pullFamily_comp
  extend := Judgmental.extension
  project := S.project
  member := S.member
  pair := S.pair
  pair_project := S.pair_project
  pair_member := S.pair_member
  member_pair := S.member_pair
  member_pull := S.member_pull

end Presentation
section ActualPresentations

open HoTTComprehension (TelescopeContext)

def lexical : Presentation where
  tuples := JudgmentalContexts.termPresentation
  Entry Γ := ConvertedQuotient.TermClass Γ.written
  family := @ConvertedQuotient.termFamily
  read := @ConvertedQuotient.readTerm
  read_family entry := Quotient.inductionOn entry (fun _ => rfl)
  read_injective := ConvertedQuotient.readTerm_injective
  read_surjective := ConvertedQuotient.readTerm_surjective
  substitute entry tuple := ConvertedQuotient.substituteTerm entry (Quotient.mk _ tuple)
  read_substitute := ConvertedQuotient.readTerm_substitute

def sequent : Presentation where
  tuples := JudgmentalContexts.sequentPresentation
  Entry Γ := ConvertedQuotient.ProofClass Γ.written
  family := @ConvertedQuotient.proofFamily
  read := @ConvertedQuotient.readProof
  read_family entry := Quotient.inductionOn entry (fun _ => rfl)
  read_injective := ConvertedQuotient.readProof_injective
  read_surjective := ConvertedQuotient.readProof_surjective
  substitute entry tuple := ConvertedQuotient.substituteProof entry (Quotient.mk _ tuple)
  read_substitute := ConvertedQuotient.readProof_substitute

noncomputable def lexicalComprehension : Comprehension := lexical.comprehension

noncomputable def sequentComprehension : Comprehension := sequent.comprehension

theorem lexical_pull_written {Γ Δ : TelescopeContext} {f : Sub Γ.size Δ.size}
    (tuple : TermTuple Γ.written Δ.written f) (entry : ConvertedQuotient.TermClass Γ.written) :
    lexical.pullEntry (JudgmentalContexts.termPresentation.tupleClass ⟨f, tuple⟩) entry =
      ConvertedQuotient.substituteTerm entry (Quotient.mk _ tuple) := rfl

theorem sequent_pull_written {Γ Δ : TelescopeContext} {f : Sub Γ.size Δ.size}
    (tuple : SubstitutionProof Γ.written Δ.written f) (entry : ConvertedQuotient.ProofClass Γ.written) :
    sequent.pullEntry (JudgmentalContexts.sequentPresentation.tupleClass ⟨f, tuple⟩) entry =
      ConvertedQuotient.substituteProof entry (Quotient.mk _ tuple) := rfl

end ActualPresentations
namespace Presentation

variable (S : Presentation) {Γ : TelescopeContext}

/-- Transport only the family index of a member along a literal class
    equality; the member's original class is retained. -/
def transportMember {A B : Family Γ} (same : A = B) (entry : S.Member A) : S.Member B :=
  ⟨entry.val, entry.property.trans same⟩

theorem transportMember_cast {A B : Family Γ} (same : A = B) (entry : S.Member A) :
    S.transportMember same entry = cast (congrArg (fun A => S.Member A) same) entry := by
  cases same
  rfl

theorem pullEntry_identity (entry : S.Entry Γ) : S.pullEntry (S.tuples.category.id Γ) entry = entry :=
  S.read_injective Γ ((S.pullEntry_reads _ entry).trans
    ((congrArg (Judgmental.pullJudgment (S.read entry)) (S.tuples.read_id Γ)).trans
      (Judgmental.pullJudgment_identity (S.read entry))))

theorem pullEntry_comp {Δ X : TelescopeContext} (entry : S.Entry Γ) (f : S.tuples.Map Δ Γ) (g : S.tuples.Map X Δ) :
    S.pullEntry g (S.pullEntry f entry) = S.pullEntry (S.tuples.composeMap g f) entry := by
  apply S.read_injective X
  calc
    _ = Judgmental.pullJudgment (S.read (S.pullEntry f entry)) (S.tuples.read g) := S.pullEntry_reads g _
    _ = Judgmental.pullJudgment (Judgmental.pullJudgment (S.read entry) (S.tuples.read f)) (S.tuples.read g) :=
      congrArg (fun value => Judgmental.pullJudgment value (S.tuples.read g)) (S.pullEntry_reads f entry)
    _ = Judgmental.pullJudgment (S.read entry) (Judgmental.comp (S.tuples.read g) (S.tuples.read f)) :=
      Judgmental.pullJudgment_comp (S.read entry) (S.tuples.read f) (S.tuples.read g)
    _ = Judgmental.pullJudgment (S.read entry) (S.tuples.read (S.tuples.composeMap g f)) :=
      congrArg (Judgmental.pullJudgment (S.read entry)) (S.tuples.read_compose g f).symm
    _ = _ := (S.pullEntry_reads (S.tuples.composeMap g f) entry).symm

theorem pullMember_identity {A : Family Γ} (entry : S.Member A) :
    S.transportMember (S.pullFamily_identity A) (S.pullMember (S.tuples.category.id Γ) entry) = entry :=
  Subtype.ext (S.pullEntry_identity entry.val)

theorem pullMember_comp {Δ X : TelescopeContext} {A : Family Γ}
    (entry : S.Member A) (f : S.tuples.Map Δ Γ) (g : S.tuples.Map X Δ) :
    S.transportMember (S.pullFamily_comp A f g) (S.pullMember g (S.pullMember f entry)) =
      S.pullMember (S.tuples.composeMap g f) entry :=
  Subtype.ext (S.pullEntry_comp entry.val f g)

noncomputable def generic (A : Family Γ) : S.Member (S.pullFamily A (S.project A)) :=
  S.transportMember (congrArg (S.pullFamily A) (S.tuples.category.id_then (S.project A)))
    (S.member A (S.tuples.category.id (HoTTComprehension.Judgmental.extension A)))

theorem generic_reads (A : Family Γ) :
    S.read (S.generic A).val =
      (Judgmental.readMember A (Judgmental.category.id (Judgmental.extension A))).val :=
  (S.member_reads A _).trans (congrArg (fun map => (Judgmental.readMember A map).val)
    (S.tuples.read_id (Judgmental.extension A)))

end Presentation

/-- A translation uses actual tuple and term operations preserving the
    written judgmental readback, with the same objects and families. -/
structure Translation (S T : Presentation) where
  tuple : ∀ {X Y map}, S.tuples.Derives X Y map → T.tuples.Derives X Y map
  entry : ∀ {Γ}, S.Entry Γ → T.Entry Γ
  entry_reads : ∀ {Γ} (value : S.Entry Γ), T.read (entry value) = S.read value

namespace Translation

open HoTTComprehension
open HoTTComprehension.Judgmental (familyOf)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

variable {S T : Presentation} (F : Translation S T) {Γ Δ : TelescopeContext}

def map (f : S.tuples.Map Δ Γ) : T.tuples.Map Δ Γ :=
  S.tuples.translateMap T.tuples F.tuple f

def functor : Functor S.tuples.category T.tuples.category :=
  S.tuples.translateFunctor T.tuples F.tuple

theorem map_reads (f : S.tuples.Map Δ Γ) : T.tuples.read (F.map f) = S.tuples.read f :=
  S.tuples.translateMap_reads T.tuples F.tuple f

theorem entry_family (entry : S.Entry Γ) : T.family (F.entry entry) = S.family entry :=
  (T.read_family (F.entry entry)).symm.trans ((congrArg familyOf (F.entry_reads entry)).trans (S.read_family entry))

def member {A : Family Γ} (entry : S.Member A) : T.Member A :=
  ⟨F.entry entry.val, (F.entry_family entry.val).trans entry.property⟩

theorem member_reads {A : Family Γ} (entry : S.Member A) :
    T.readMember (F.member entry) = S.readMember entry :=
  Subtype.ext (F.entry_reads entry.val)

theorem pullFamily_eq (A : Family Γ) (f : S.tuples.Map Δ Γ) :
    T.pullFamily A (F.map f) = S.pullFamily A f :=
  congrArg (Judgmental.pullFamily A) (F.map_reads f)

/-- The original substituted entry is preserved strictly by translation. -/
theorem pullEntry_eq (entry : S.Entry Γ) (f : S.tuples.Map Δ Γ) :
    F.entry (S.pullEntry f entry) = T.pullEntry (F.map f) (F.entry entry) := by
  apply T.read_injective Δ
  calc
    _ = S.read (S.pullEntry f entry) := F.entry_reads _
    _ = Judgmental.pullJudgment (S.read entry) (S.tuples.read f) := S.pullEntry_reads f entry
    _ = Judgmental.pullJudgment (T.read (F.entry entry)) (T.tuples.read (F.map f)) := by
      rw [F.entry_reads entry, F.map_reads f]
    _ = _ := (T.pullEntry_reads (F.map f) (F.entry entry)).symm

theorem pullMember_eq (f : S.tuples.Map Δ Γ) {A : Family Γ} (entry : S.Member A) :
    T.transportMember (F.pullFamily_eq A f).symm (F.member (S.pullMember f entry)) =
      T.pullMember (F.map f) (F.member entry) :=
  Subtype.ext (F.pullEntry_eq entry.val f)

theorem project_eq (A : Family Γ) : F.map (S.project A) = T.project A := by
  apply T.tuples.read_injective
  exact (F.map_reads (S.project A)).trans ((S.project_reads A).trans (T.project_reads A).symm)

private theorem memberFamily_eq (A : Family Γ) (f : S.tuples.Map Δ (Judgmental.extension A)) :
    S.pullFamily A (S.tuples.composeMap f (S.project A)) =
      T.pullFamily A (T.tuples.composeMap (F.map f) (T.project A)) :=
  congrArg (Judgmental.pullFamily A) ((S.project_comp_reads A f).trans
    ((congrArg (fun map => Judgmental.comp map (Judgmental.projection A)) (F.map_reads f).symm).trans
      (T.project_comp_reads A (F.map f)).symm))

/-- The actual generic-member evaluation is preserved after the exact
    family-index transport. -/
theorem member_eq (A : Family Γ) (f : S.tuples.Map Δ (Judgmental.extension A)) :
    T.transportMember (F.memberFamily_eq A f) (F.member (S.member A f)) = T.member A (F.map f) := by
  apply Subtype.ext
  apply T.read_injective Δ
  exact (F.entry_reads (S.member A f).val).trans ((S.member_reads A f).trans
    ((congrArg (fun map => (Judgmental.readMember A map).val) (F.map_reads f).symm).trans
      (T.member_reads A (F.map f)).symm))

theorem extension_eq (A : Family Γ) :
    F.functor.obj (S.comprehension.extend A) = T.comprehension.extend A := rfl

include F in
theorem projectFamily_eq (A : Family Γ) : T.pullFamily A (T.project A) = S.pullFamily A (S.project A) :=
  (congrArg (T.pullFamily A) (F.project_eq A).symm).trans (F.pullFamily_eq A (S.project A))

theorem generic_eq (A : Family Γ) :
    T.transportMember (F.projectFamily_eq A).symm (F.member (S.generic A)) = T.generic A := by
  apply Subtype.ext
  apply T.read_injective _
  exact (F.entry_reads (S.generic A).val).trans ((S.generic_reads A).trans (T.generic_reads A).symm)

/-- Pairing keeps the actual original tuple and member class. -/
theorem pair_eq (A : Family Γ) (f : S.tuples.Map Δ Γ) (entry : S.Member (S.pullFamily A f)) :
    F.map (S.pair A f entry) =
      T.pair A (F.map f) (T.transportMember (F.pullFamily_eq A f).symm (F.member entry)) := by
  let changed := T.transportMember (F.pullFamily_eq A f).symm (F.member entry)
  apply T.tuples.read_injective
  have same := Presentation.nameMember_congr (F.map_reads f).symm
    (a := S.readMember entry) (b := T.readMember changed) (F.entry_reads entry.val).symm
  exact (F.map_reads (S.pair A f entry)).trans ((S.pair_reads A f entry).trans
    (same.trans (T.pair_reads A (F.map f) changed).symm))

end Translation

/-- The actual constructive compiler and its actual reverse act on
    both components of the split comprehension. -/
def compile : Translation lexical sequent where
  tuple := TermTuple.compile
  entry := ConvertedQuotient.compile
  entry_reads := ConvertedQuotient.compile_reads

def reverse : Translation sequent lexical where
  tuple := SubstitutionProof.toTermTuple
  entry := ConvertedQuotient.reverse
  entry_reads := ConvertedQuotient.reverse_reads

theorem compile_functor : compile.functor = JudgmentalContexts.compile := rfl

theorem reverse_functor : reverse.functor = JudgmentalContexts.reverse := rfl

@[simp] theorem reverse_compile_map {Γ Δ : TelescopeContext} (f : lexical.tuples.Map Δ Γ) :
    reverse.map (compile.map f) = f :=
  lexical.tuples.read_injective ((reverse.map_reads _).trans (compile.map_reads f))

@[simp] theorem compile_reverse_map {Γ Δ : TelescopeContext} (f : sequent.tuples.Map Δ Γ) :
    compile.map (reverse.map f) = f :=
  sequent.tuples.read_injective ((compile.map_reads _).trans (reverse.map_reads f))

@[simp] theorem reverse_compile_member {Γ : TelescopeContext} {A : Family Γ} (entry : lexical.Member A) :
    reverse.member (compile.member entry) = entry :=
  Subtype.ext (lexical.read_injective Γ ((reverse.entry_reads _).trans (compile.entry_reads _)))

@[simp] theorem compile_reverse_member {Γ : TelescopeContext} {A : Family Γ} (entry : sequent.Member A) :
    compile.member (reverse.member entry) = entry :=
  Subtype.ext (sequent.read_injective Γ ((compile.entry_reads _).trans (reverse.entry_reads _)))

section WrittenOperations

open HoTTComprehension.Judgmental (classOf familyClass judgmentClass familyRepresentative)
open RawBinders (Expr Substitution)

variable {Γ Δ : TelescopeContext}

theorem lexical_project_written (A : Family Γ) :
    lexical.project A = JudgmentalContexts.termPresentation.tupleClass (X := Judgmental.extension A) (Y := Γ)
      ⟨Substitution.projection Γ.size, .project (familyRepresentative A).property⟩ :=
  lexical.tuples.read_injective (lexical.project_reads A)

theorem sequent_project_written (A : Family Γ) :
    sequent.project A = JudgmentalContexts.sequentPresentation.tupleClass (X := Judgmental.extension A) (Y := Γ)
      ⟨Substitution.projection Γ.size, .project (familyRepresentative A).property⟩ :=
  sequent.tuples.read_injective (sequent.project_reads A)

private theorem pullFamily_written (A : Family Γ) (map : Hom Δ Γ) :
    Judgmental.pullFamily A (classOf map) = familyClass (pullType (familyRepresentative A) map) :=
  congrArg (fun family => Judgmental.pullFamily family (classOf map)) (Judgmental.familyClass_representative A).symm

private theorem readMember_written_coordinate (A : Family Γ) (map : Hom Δ (Judgmental.extension A)) :
    (Judgmental.readMember A (classOf map)).val =
      let address : Fin (Γ.size+1) := 0
      let written : HoTTRaw.Term (Γ.size+1) := .var address
      let checked := (HoTTJudgments.HasTerm.var address (Judgmental.extension A).formed).substitute map.property
      judgmentClass ⟨⟨_, checked.type_formed⟩, ⟨written.substitute map.val, checked⟩⟩ := by
  let R := familyRepresentative A
  have typeRead :
      (pullType R (thenDo map (project R))).val = ((Judgmental.extension A).written.lookup 0).substitute map.val :=
    (Expr.substitute_comp (Substitution.projection Γ.size) map.val R.val).symm.trans
      (congrArg (fun type => type.substitute map.val) (HoTTJudgments.substitute_projection R.val))
  exact (Judgmental.readMember_literal A map rfl).trans
    (congrArg judgmentClass (Judgmental.writtenJudgment_ext (Subtype.ext typeRead) rfl))

theorem lexical_member_written (A : Family Γ) {f : Sub (Γ.size+1) Δ.size}
    (tuple : TermTuple (Judgmental.extension A).written Δ.written f) :
    (lexical.member A (JudgmentalContexts.termPresentation.tupleClass ⟨f, tuple⟩)).val =
      Quotient.mk _ (ConvertedQuotient.writtenTerm (tuple.coordinate 0)) := by
  apply lexical.read_injective Δ
  exact (lexical.member_reads A _).trans (readMember_written_coordinate A (⟨f, tuple.typed⟩ : Hom Δ (Judgmental.extension A)))

theorem sequent_member_written (A : Family Γ) {f : Sub (Γ.size+1) Δ.size}
    (tuple : SubstitutionProof (Judgmental.extension A).written Δ.written f) :
    (sequent.member A (JudgmentalContexts.sequentPresentation.tupleClass ⟨f, tuple⟩)).val =
      Quotient.mk _ (ConvertedQuotient.writtenProof (tuple.coordinate 0)) := by
  apply sequent.read_injective Δ
  exact (sequent.member_reads A _).trans (readMember_written_coordinate A (⟨f, tuple.read⟩ : Hom Δ (Judgmental.extension A)))

private theorem nameMember_written (A : Family Γ) (map : Hom Δ Γ)
    (value : TermAt (pullType (familyRepresentative A) map)) :
    Judgmental.nameMember A (classOf map) ⟨(Judgmental.named value).val, (pullFamily_written A map).symm⟩ =
      classOf (HoTTComprehension.pair (familyRepresentative A) map value) := by
  let R := familyRepresentative A
  let extensionMap := HoTTComprehension.pair R map value
  have projectRead := HoTTComprehension.pair_project R map value
  have base : Judgmental.comp (classOf extensionMap) (Judgmental.projection A) = classOf map :=
    congrArg (classOf : Hom Δ Γ → Arrow Δ Γ) projectRead
  have memberRead : (Judgmental.readMember A (classOf extensionMap)).val = (Judgmental.named value).val :=
    (Judgmental.readMember_literal A extensionMap rfl).trans
      (congrArg judgmentClass (Judgmental.writtenJudgment_ext (congrArg (pullType R) projectRead) rfl))
  have compare := Presentation.nameMember_congr base.symm
    (a := ⟨(Judgmental.named value).val, (pullFamily_written A map).symm⟩)
    (b := Judgmental.readMember A (classOf extensionMap)) memberRead.symm
  exact compare.trans (Judgmental.readMember_pairing A (classOf extensionMap))

theorem lexical_pair_written (A : Family Γ) {f : Sub Γ.size Δ.size} {a : HoTTRaw.Term Δ.size}
    (tuple : TermTuple Γ.written Δ.written f)
    (value : TermDerivation Δ.written a ((familyRepresentative A).val.substitute f)) :
    lexical.pair A (JudgmentalContexts.termPresentation.tupleClass ⟨f, tuple⟩)
      ⟨Quotient.mk _ (ConvertedQuotient.writtenTerm value), (pullFamily_written A ⟨f, tuple.typed⟩).symm⟩ =
      JudgmentalContexts.termPresentation.tupleClass (X := Δ) (Y := Judgmental.extension A)
        ⟨f.snoc a, .pair (familyRepresentative A).property tuple value⟩ := by
  apply lexical.tuples.read_injective
  exact (lexical.pair_reads A _ _).trans (nameMember_written A ⟨f, tuple.typed⟩ ⟨a, value.typed⟩)

theorem sequent_pair_written (A : Family Γ) {f : Sub Γ.size Δ.size} {a : HoTTRaw.Term Δ.size}
    (tuple : SubstitutionProof Γ.written Δ.written f)
    (value : Proof Δ.written a ((familyRepresentative A).val.substitute f)) :
    sequent.pair A (JudgmentalContexts.sequentPresentation.tupleClass ⟨f, tuple⟩)
      ⟨Quotient.mk _ (ConvertedQuotient.writtenProof value), (pullFamily_written A ⟨f, tuple.read⟩).symm⟩ =
      JudgmentalContexts.sequentPresentation.tupleClass (X := Δ) (Y := Judgmental.extension A)
        ⟨f.snoc a, .pair (familyRepresentative A).property tuple value⟩ := by
  apply sequent.tuples.read_injective
  exact (sequent.pair_reads A _ _).trans (nameMember_written A ⟨f, tuple.read⟩ ⟨a, value.read⟩)

end WrittenOperations
end SyntacticCwF.HoTTSequent.JudgmentalComprehensions
