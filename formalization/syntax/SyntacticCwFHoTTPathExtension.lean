import SyntacticCwFHoTTContextTransport

namespace SyntacticCwF.HoTTComprehension.PathExtension

open HoTTJudgments (HasTerm Formed TermEquality TypeEquality substitute_identityType)
open HoTTRaw (Term)
open RawBinders (Expr Substitution)

variable {X : TelescopeContext} (P : ContextPath contexts X) (B : TypeAt X)

/-- The written transport used in the new path declaration. Only its
    typing, literal substitution, and reindexed reflexivity computation
    are used to construct the larger context and its three path maps. -/
structure TransportRule where
  term : {Y : TelescopeContext} → Hom Y P.total → Term Y.size → Term Y.size
  typed : ∀ {Y : TelescopeContext} (path : Hom Y P.total) {value : Term Y.size},
    HasTerm Y.written value (pullType B (thenDo path P.source)).val →
    HasTerm Y.written (term path value) (pullType B (thenDo path P.target)).val
  natural : ∀ {Y Z : TelescopeContext} (path : Hom Y P.total) (map : Hom Z Y) (value : Term Y.size),
    (term path value).substitute map.val = term (thenDo map path) (value.substitute map.val)
  beta : ∀ {Y : TelescopeContext} (map : Hom Y X) {value : Term Y.size},
    HasTerm Y.written value (pullType B map).val →
    TermEquality Y.written (term (thenDo map P.refl) value) value (pullType B map).val

def transportFromElimination (elimination : PathElimination P) : TransportRule P B where
  term := fun p value => ContextTransport.term P elimination B p value
  typed := fun {_} p {_} h => ContextTransport.term_typed P elimination B p h
  natural p map value := ContextTransport.term_pull P elimination B p map value
  beta := fun {_} map {_} h => ContextTransport.beta_over P elimination B map h

abbrev LeftDomain : TypeAt P.total := pullType B P.source
abbrev RightDomain : TypeAt (extend (LeftDomain P B)) :=
  pullType (pullType B P.target) (project (LeftDomain P B))

abbrev BeforeProof := extend (RightDomain P B)

def oldPath : Hom (BeforeProof P B) P.total :=
  thenDo (project (RightDomain P B)) (project (LeftDomain P B))

abbrev leftBase : Hom (BeforeProof P B) X := thenDo (oldPath P B) P.source
abbrev rightBase : Hom (BeforeProof P B) X := thenDo (oldPath P B) P.target

private theorem lower_type :
    pullType (LeftDomain P B) (oldPath P B) = pullType B (leftBase P B) :=
  pullType_comp B P.source (oldPath P B)

private theorem upper_type :
    pullType (RightDomain P B) (thenDo (identity (BeforeProof P B)) (project (RightDomain P B))) =
      pullType B (rightBase P B) := by
  have identityRead : thenDo (identity (BeforeProof P B)) (project (RightDomain P B)) = project (RightDomain P B) :=
    contexts.id_then (project (RightDomain P B))
  rw [identityRead]
  exact (pullType_comp (pullType B P.target) (project (LeftDomain P B)) (project (RightDomain P B))).trans
    (pullType_comp B P.target (oldPath P B))

def lowerMember : TermAt (pullType B (leftBase P B)) :=
  let prior := member (LeftDomain P B) (project (RightDomain P B))
  ⟨prior.val, congrArg Subtype.val (lower_type P B) ▸ prior.property⟩

def upperMember : TermAt (pullType B (rightBase P B)) :=
  let prior := member (RightDomain P B) (identity (BeforeProof P B))
  ⟨prior.val, congrArg Subtype.val (upper_type P B) ▸ prior.property⟩

def leftRead : Hom (BeforeProof P B) (extend B) := pair B (leftBase P B) (lowerMember P B)

def rightRead : Hom (BeforeProof P B) (extend B) := pair B (rightBase P B) (upperMember P B)

variable (transport : TransportRule P B)

/-- The new field compares the transported first member against the
    second member in the actual target family over the old path. -/
def proofType : TypeAt (BeforeProof P B) :=
  let family := pullType B (rightBase P B)
  let lower := transport.term (oldPath P B) (lowerMember P B).val
  ⟨HoTTRaw.identity family.val lower (upperMember P B).val,
    .identity family.property (transport.typed (oldPath P B) (lowerMember P B).property) (upperMember P B).property⟩

abbrev PathTotal := extend (proofType P B transport)

def source : Hom (PathTotal P B transport) (extend B) :=
  thenDo (project (proofType P B transport)) (leftRead P B)

def target : Hom (PathTotal P B transport) (extend B) :=
  thenDo (project (proofType P B transport)) (rightRead P B)

def previousPath : Hom (PathTotal P B transport) P.total :=
  thenDo (project (proofType P B transport)) (oldPath P B)

theorem source_over :
    thenDo (source P B transport) (project B) = thenDo (previousPath P B transport) P.source :=
  (contexts.assoc _ _ _).trans ((congrArg (thenDo (project (proofType P B transport))) (pair_project B _ _)).trans
    (contexts.assoc _ _ _).symm)

theorem target_over :
    thenDo (target P B transport) (project B) = thenDo (previousPath P B transport) P.target :=
  (contexts.assoc _ _ _).trans ((congrArg (thenDo (project (proofType P B transport))) (pair_project B _ _)).trans
    (contexts.assoc _ _ _).symm)

section Reflexivity

private def forcedPath : Hom (extend B) P.total := thenDo (project B) P.refl

private def generic : TermAt (pullType B (project B)) := by
  let term := member B (identity (extend B))
  have reads : (pullType B (thenDo (identity (extend B)) (project B))).val = (pullType B (project B)).val :=
    congrArg (fun f => (pullType B f).val) (contexts.id_then (project B))
  exact ⟨term.val, Eq.mp (congrArg (HasTerm (extend B).written term.val) reads) term.property⟩

private theorem forced_source : thenDo (forcedPath P B) P.source = project B :=
  (contexts.assoc _ _ _).trans
    ((congrArg (thenDo (project B)) P.refl_source).trans (contexts.then_id (project B)))

private theorem forced_target : thenDo (forcedPath P B) P.target = project B :=
  (contexts.assoc _ _ _).trans
    ((congrArg (thenDo (project B)) P.refl_target).trans (contexts.then_id (project B)))

private theorem first_diag_type : pullType (LeftDomain P B) (forcedPath P B) = pullType B (project B) :=
  (pullType_comp B P.source (forcedPath P B)).trans (congrArg (pullType B) (forced_source P B))

private def firstDiagonal : Hom (extend B) (extend (LeftDomain P B)) :=
  pair (LeftDomain P B) (forcedPath P B)
    ⟨(generic B).val, (congrArg Subtype.val (first_diag_type P B)).symm ▸ (generic B).property⟩

private theorem second_diag_type : pullType (RightDomain P B) (firstDiagonal P B) = pullType B (project B) :=
  (pullType_comp (pullType B P.target) (project (LeftDomain P B)) (firstDiagonal P B)).trans
    ((congrArg (pullType (pullType B P.target)) (pair_project (LeftDomain P B) _ _)).trans
      ((pullType_comp B P.target (forcedPath P B)).trans (congrArg (pullType B) (forced_target P B))))

/-- The first two members of the new diagonal copy the same actual
    generic variable. None of their typing uses computation of transport. -/
def memberDiagonal : Hom (extend B) (BeforeProof P B) :=
  pair (RightDomain P B) (firstDiagonal P B)
    ⟨(generic B).val, (congrArg Subtype.val (second_diag_type P B)).symm ▸ (generic B).property⟩

theorem memberDiagonal_oldPath : thenDo (memberDiagonal P B) (oldPath P B) = forcedPath P B :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow (project (LeftDomain P B))) (pair_project (RightDomain P B) _ _)).trans
      (pair_project (LeftDomain P B) _ _))

private theorem diagonal_leftBase : thenDo (memberDiagonal P B) (leftBase P B) = project B :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow P.source) (memberDiagonal_oldPath P B)).trans (forced_source P B))

private theorem diagonal_rightBase : thenDo (memberDiagonal P B) (rightBase P B) = project B :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow P.target) (memberDiagonal_oldPath P B)).trans (forced_target P B))

theorem memberDiagonal_left :
    thenDo (memberDiagonal P B) (leftRead P B) = identity (extend B) := by
  apply Subtype.ext
  funext address
  exact Fin.cases rfl (fun earlier => congrArg (fun arrow => arrow.val earlier) (diagonal_leftBase P B)) address

theorem memberDiagonal_right :
    thenDo (memberDiagonal P B) (rightRead P B) = identity (extend B) := by
  apply Subtype.ext
  funext address
  exact Fin.cases rfl (fun earlier => congrArg (fun arrow => arrow.val earlier) (diagonal_rightBase P B)) address

theorem proofType_onDiagonal :
    (pullType (proofType P B transport) (memberDiagonal P B)).val =
      HoTTRaw.identity (pullType B (project B)).val
        (transport.term (forcedPath P B) (generic B).val) (generic B).val := by
  have typeRead := (pullType_comp B (rightBase P B) (memberDiagonal P B)).trans
    (congrArg (pullType B) (diagonal_rightBase P B))
  change (HoTTRaw.identity (pullType B (rightBase P B)).val
    (transport.term (oldPath P B) (lowerMember P B).val) (upperMember P B).val).substitute (memberDiagonal P B).val = _
  have read : ((pullType B (rightBase P B)).val).substitute (memberDiagonal P B).val =
      (pullType B (project B)).val := congrArg Subtype.val typeRead
  rw [substitute_identityType, read, transport.natural, memberDiagonal_oldPath]
  rfl

private def checkedReflexivity :
    TermAt (pullType (proofType P B transport) (memberDiagonal P B)) := by
  let value := generic B
  refine ⟨HoTTRaw.refl (pullType B (project B)).val value.val, ?_⟩
  rw [proofType_onDiagonal]
  exact (HasTerm.refl (pullType B (project B)).property value.property).convert
    (.identityLeft (pullType B (project B)).property (transport.beta (project B) value.property).symm value.property)

/-- The complete reflexivity substitution has the actual last
    reflexivity term, checked by the supplied typed transport β. -/
def reflexivity : Hom (extend B) (PathTotal P B transport) :=
  pair (proofType P B transport) (memberDiagonal P B) (checkedReflexivity P B transport)

theorem reflexivity_oldPath :
    thenDo (reflexivity P B transport) (previousPath P B transport) = forcedPath P B :=
  (contexts.assoc _ _ _).symm.trans ((congrArg (fun arrow => thenDo arrow (oldPath P B))
    (pair_project (proofType P B transport) _ _)).trans (memberDiagonal_oldPath P B))

/-- The arbitrary contextual path extends by one displayed family,
    with both reflexivity equations in literal typed substitutions. -/
def extended : ContextPath contexts (extend B) where
  total := PathTotal P B transport
  source := source P B transport
  target := target P B transport
  refl := reflexivity P B transport
  refl_source := (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow (leftRead P B)) (pair_project (proofType P B transport) _ _)).trans
      (memberDiagonal_left P B))
  refl_target := (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow (rightRead P B)) (pair_project (proofType P B transport) _ _)).trans
      (memberDiagonal_right P B))

end Reflexivity

abbrev extendPath (elimination : PathElimination P) : ContextPath contexts (extend B) :=
  extended P B (transportFromElimination P B elimination)

end SyntacticCwF.HoTTComprehension.PathExtension
