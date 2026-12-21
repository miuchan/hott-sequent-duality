import SyntacticCwFHoTTIteratedIdentity
import SyntacticCwFHoTTUnivalenceParameter

namespace SyntacticCwF.HoTTComprehension.Parameter

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open HoTTComprehension (Hom)

/-- A written context equipped with an interpretation of a fixed parameter context. -/
structure Object (P : TelescopeContext) where
  context : TelescopeContext
  parameter : Hom context P

variable {P : TelescopeContext} {W X Y : Object P}

abbrev Arrow (X Y : Object P) := { f : Hom X.context Y.context // thenDo f Y.parameter = X.parameter }

def identity (X : Object P) : Arrow X X := ⟨HoTTComprehension.identity X.context, contexts.id_then X.parameter⟩

def compose (f : Arrow W X) (g : Arrow X Y) : Arrow W Y :=
  ⟨thenDo f.val g.val, (contexts.assoc f.val g.val Y.parameter).trans ((congrArg (thenDo f.val) g.property).trans f.property)⟩

abbrev parameterContexts (P : TelescopeContext) : SortCategory where
  Obj := Object P
  Hom := Arrow
  id := identity
  thenDo := compose
  id_then f := Subtype.ext (contexts.id_then f.val)
  then_id f := Subtype.ext (contexts.then_id f.val)
  assoc f g h := Subtype.ext (contexts.assoc f.val g.val h.val)

abbrev TypeOver (X : Object P) := TypeAt X.context

def extended (A : TypeOver X) : Object P := ⟨extend A, thenDo (project A) X.parameter⟩

def projection (A : TypeOver X) : Arrow (extended A) X := ⟨project A, rfl⟩

def pairing (A : TypeOver Y) (f : Arrow X Y) (a : TermAt (pullType A f.val)) : Arrow X (extended A) :=
  ⟨pair A f.val a, (contexts.assoc (pair A f.val a) (project A) Y.parameter).symm.trans
    ((congrArg (fun map => thenDo map Y.parameter) (pair_project A f.val a)).trans f.property)⟩

/-- Comprehension preserves the parameter map literally and uses the original
    dependent declarations, terms and substitution. -/
def comprehensionWith (P : TelescopeContext) : Comprehension where
  contexts := parameterContexts P
  Ty := TypeOver
  Tm := TermAt
  pullTy A f := pullType A f.val
  pullTm f a := pullTerm f.val a
  pullTy_identity := pullType_identity
  pullTy_comp A f g := pullType_comp A f.val g.val
  extend := extended
  project := projection
  member A f := member A f.val
  pair := pairing
  pair_project A f a := Subtype.ext (pair_project A f.val a)
  pair_member A f a := pair_member A f.val a
  member_pair A f := Subtype.ext (member_pair A f.val)
  member_pull A f g := member_pull A f.val g.val

def baseObject (P : TelescopeContext) : Object P := ⟨P, HoTTComprehension.identity P⟩

def toBase (X : Object P) : Arrow X (baseObject P) := ⟨X.parameter, contexts.then_id X.parameter⟩

theorem toBase_unique (f : Arrow X (baseObject P)) : f = toBase X :=
  Subtype.ext ((contexts.then_id f.val).symm.trans f.property)

variable {C : TypeAt emptyContext}

/-- Every context equipped with the closed parameter has an actual term
    at the weakening of its closed type. -/
def value (X : Object (extend C)) : TermAt (pullType C (forgetAll X.context)) :=
  readOver C (forgetAll X.context) ⟨X.parameter, forget_unique _⟩

theorem value_reads (X : Object (extend C)) : (value X).val = X.parameter.val (0 : Fin 1) :=
  readOver_value C _ _

def withValue (Γ : TelescopeContext) (term : TermAt (pullType C (forgetAll Γ))) : Object (extend C) :=
  ⟨Γ, (nameOver C (forgetAll Γ) term).val⟩

@[simp] theorem value_withValue (Γ : TelescopeContext) (term : TermAt (pullType C (forgetAll Γ))) :
    value (withValue Γ term) = term :=
  readOver_nameOver C (forgetAll Γ) term

@[simp] theorem withValue_value (X : Object (extend C)) : withValue X.context (value X) = X := by
  have same := nameOver_readOver C (forgetAll X.context) ⟨X.parameter, forget_unique _⟩
  exact congrArg (fun named => Object.mk X.context named.val) same

/-- Arrows preserve the named parameter strictly, with equality of the
    written reindexing; the displayed type comparison is substitution fusion. -/
theorem value_natural {X Y : Object (extend C)} (f : Arrow X Y) : HEq (pullTerm f.val (value Y)) (value X) := by
  let composed : Over C (thenDo f.val (forgetAll Y.context)) :=
    Over.pull (⟨Y.parameter, forget_unique _⟩ : Over C (forgetAll Y.context)) f.val
  have refer : thenDo f.val (forgetAll Y.context) = forgetAll X.context := forget_unique _
  have reads : HEq (readOver C (thenDo f.val (forgetAll Y.context)) composed) (value X) := by
    let named : Over C (forgetAll X.context) := ⟨composed.val, refer ▸ composed.property⟩
    have compare : HEq (readOver C (thenDo f.val (forgetAll Y.context)) composed) (readOver C (forgetAll X.context) named) :=
      rebase C refer composed
    have same : named = (⟨X.parameter, forget_unique _⟩ : Over C (forgetAll X.context)) :=
      Subtype.ext f.property
    exact compare.trans (heq_of_eq (congrArg (readOver C (forgetAll X.context)) same))
  exact (readOver_pull C (forgetAll Y.context) ⟨Y.parameter, forget_unique _⟩ f.val).symm.trans reads
where
  rebase (C : TypeAt emptyContext) {Z : TelescopeContext} {u v : Hom Z emptyContext} (same : u = v)
      (lift : Over C u) : HEq (readOver C u lift) (readOver C v ⟨lift.val, same ▸ lift.property⟩) := by
    cases same
    rfl

def uaClosedType : TypeAt emptyContext := ⟨HoTTUnivalence.uaType, HoTTUnivalence.uaType_formed⟩

abbrev UnivalentContext := Object (extend uaClosedType)

/-- The extension by the paper's closed univalence parameter has the same
    comprehension operations and a substitution-natural named term. -/
def univalentComprehension : Comprehension := comprehensionWith (extend uaClosedType)

def univalence (X : UnivalentContext) : TermAt (pullType uaClosedType (forgetAll X.context)) := value X

theorem univalence_natural {X Y : UnivalentContext} (f : Arrow X Y) :
    HEq (pullTerm f.val (univalence Y)) (univalence X) := value_natural f

end SyntacticCwF.HoTTComprehension.Parameter
