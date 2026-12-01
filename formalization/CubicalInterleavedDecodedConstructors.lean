import CubicalPrincipalMatchingDecodedConstructors

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

universe m

/-- Interleaved decoded constructor binders. The parameter of a large
    external binder is chosen in the host, independently of the values of
    retained small slots. Its branches can see the earlier external tags. -/
inductive Telescope (J : SortCategory.{m,m}) : Arity J → Type (m+1) where
  | result {prior} (sort : J.Obj) (cube : Nat) : Telescope J prior
  | small {prior} (sort : J.Obj) (cube : Nat) (next : Telescope J (prior.small sort cube)) :
      Telescope J prior
  | smallProduct {prior} (Index : Type m) (sort : Index → J.Obj) (cube : Index → Nat)
      (next : Telescope J (.extend prior Index sort cube)) : Telescope J prior
  | external {prior} (Index : Type m) (next : Index → Telescope J prior) : Telescope J prior

namespace Telescope

variable {J : SortCategory.{m,m}}

def Instance : ∀ {prior : Arity J}, Telescope J prior → Type m
  | _, .result _ _ => PUnit
  | _, .small _ _ next => next.Instance
  | _, .smallProduct _ _ _ next => next.Instance
  | _, .external Index next => (tag : Index) × (next tag).Instance

def head : ∀ {prior : Arity J} (declaration : Telescope J prior), declaration.Instance → Head J
  | prior, .result sort cube, _ => ⟨prior, sort, cube⟩
  | _, .small _ _ next, label => next.head label
  | _, .smallProduct _ _ _ next, label => next.head label
  | _, .external _ next, label => (next label.1).head label.2

/-- Carry the retained slot table through the binders. Large arguments
    become registry tags, and every final branch receives its own actual
    small arity and result profile. -/
def lower : ∀ {prior : Arity J}, Telescope J prior → Declaration J
  | prior, .result sort cube => .decoded ⟨prior, sort, cube⟩
  | _, .small _ _ next => next.lower
  | _, .smallProduct _ _ _ next => next.lower
  | _, .external Index next => .external Index (fun tag => (next tag).lower)

def encode : ∀ {prior : Arity J} (declaration : Telescope J prior), declaration.Instance → declaration.lower.Instance
  | _, .result _ _, label => label
  | _, .small _ _ next, label => next.encode label
  | _, .smallProduct _ _ _ next, label => next.encode label
  | _, .external _ next, label => ⟨label.1, (next label.1).encode label.2⟩

def decode : ∀ {prior : Arity J} (declaration : Telescope J prior), declaration.lower.Instance → declaration.Instance
  | _, .result _ _, label => label
  | _, .small _ _ next, label => next.decode label
  | _, .smallProduct _ _ _ next, label => next.decode label
  | _, .external _ next, label => ⟨label.1, (next label.1).decode label.2⟩

theorem decode_encode {prior : Arity J} (declaration : Telescope J prior) :
    ∀ label, declaration.decode (declaration.encode label) = label := by
  induction declaration with
  | result => intro label; rfl
  | small _ _ _ ih => exact ih
  | smallProduct _ _ _ _ ih => exact ih
  | external _ next ih =>
    rintro ⟨tag, label⟩
    exact congrArg (Sigma.mk tag) (ih tag label)

theorem encode_decode {prior : Arity J} (declaration : Telescope J prior) :
    ∀ label, declaration.encode (declaration.decode label) = label := by
  induction declaration with
  | result => intro label; rfl
  | small _ _ _ ih => exact ih
  | smallProduct _ _ _ _ ih => exact ih
  | external _ next ih =>
    intro label
    exact congrArg (Sigma.mk label.1) (ih label.1 label.2)

theorem head_lower {prior : Arity J} (declaration : Telescope J prior) :
    ∀ label, declaration.lower.head (declaration.encode label) = declaration.head label := by
  induction declaration with
  | result => intro label; rfl
  | small _ _ _ ih => exact ih
  | smallProduct _ _ _ _ ih => exact ih
  | external _ next ih =>
    intro label
    exact ih label.1 label.2

end Telescope

structure InterleavedSignature (J : SortCategory.{m,m}) where
  Constructor : Type m
  declare : Constructor → Telescope J .empty

namespace InterleavedSignature

variable {J : SortCategory.{m,m}} (signature : InterleavedSignature J)

def lower : Signature J where
  Constructor := signature.Constructor
  declare name := (signature.declare name).lower

abbrev Operation := (name : signature.Constructor) × (signature.declare name).Instance

def encode (op : signature.Operation) : signature.lower.Operation :=
  ⟨op.1, (signature.declare op.1).encode op.2⟩

def decode (op : signature.lower.Operation) : signature.Operation :=
  ⟨op.1, (signature.declare op.1).decode op.2⟩

theorem decode_encode (op : signature.Operation) : signature.decode (signature.encode op) = op :=
  congrArg (Sigma.mk op.1) ((signature.declare op.1).decode_encode op.2)

theorem encode_decode (op : signature.lower.Operation) : signature.encode (signature.decode op) = op :=
  congrArg (Sigma.mk op.1) ((signature.declare op.1).encode_decode op.2)

abbrev head (op : signature.Operation) := (signature.declare op.1).head op.2

theorem head_lower (op : signature.Operation) : signature.lower.head (signature.encode op) = signature.head op :=
  (signature.declare op.1).head_lower op.2

/-- Attach the dependent telescope at the original source head, then
    transport it across the exact equality of generated head profiles. -/
def lowerDomains (source : ∀ op : signature.Operation, Signature.Context signature.lower (signature.head op).inputs) :
    Signature.Domains signature.lower where
  context op :=
    let original := signature.decode op
    let agreement := (signature.head_lower original).symm.trans
      (congrArg signature.lower.head (signature.encode_decode op))
    cast (congrArg (fun head => Signature.Context signature.lower head.inputs) agreement) (source original)

/-- Domains and higher declarations indexed by the written
    (interleaved) operation instances. -/
structure Rules (signature : InterleavedSignature J) where
  context : ∀ op : signature.Operation, Signature.Context signature.lower (signature.head op).inputs
  IndexLaw : J.Obj → Nat → Type m
  indexEquation : ∀ {i d}, IndexLaw i d → Signature.Equation signature.lower i d
  Identity : Type m
  cell : Identity → signature.Operation
  dimension : Identity → Nat
  identity : ∀ name, Signature.IdentityConstructor signature.lower (signature.encode (cell name)) (dimension name)

def Rules.lower {signature : InterleavedSignature J} (rules : signature.Rules) : signature.lower.Presentation where
  domains := signature.lowerDomains rules.context
  IndexLaw := rules.IndexLaw
  indexEquation := rules.indexEquation
  Identity := rules.Identity
  cell name := signature.encode (rules.cell name)
  dimension := rules.dimension
  identity := rules.identity

end InterleavedSignature

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
