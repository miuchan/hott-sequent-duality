import CubicalSignatureSurface
import CubicalConstructorIdentityIntegration

namespace NatCubical.Glue.Sections.SignatureLexical

open SignatureIdentityCompiler SignatureSurface
open ConstructorIdentityIntegration (NamedLine)
open BoundSides (CubeSub)

universe u

section Lifting

variable {Γ Δ : Context.{u}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{u})

abbrev original := (Russell.decodeFibrant code).family
abbrev current := (Russell.decodeFibrant (change.thenMap code)).family

private theorem agree : (original code).reindex change = current change code :=
  congrArg Fibrant.family
    ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)

def decodedMap : FamilyMap (current change code).projection (original code).projection change :=
  (original code).realizedMap change (agree change code)

def decodedLift : (decodedMap change code).Lift :=
  (original code).realizedLift change (agree change code)

variable (selected : Map Δ (original code).total)
  (selected_at : ∀ {d} (parameter : Δ.At d), (selected.apply parameter).1 = change.apply parameter)

private def atTerm (parameter : Δ.At d) : (current change code).total.At d :=
  (decodedLift change code).lift parameter (selected.apply parameter) (selected_at parameter)

theorem atTerm_base (parameter : Δ.At d) : (atTerm change code selected selected_at parameter).1 = parameter :=
  (decodedLift change code).lift_parameter parameter (selected.apply parameter) (selected_at parameter)

theorem atTerm_reads (parameter : Δ.At d) :
    (decodedMap change code).value.apply (atTerm change code selected selected_at parameter) = selected.apply parameter :=
  (decodedLift change code).lift_value parameter (selected.apply parameter) (selected_at parameter)

def member : MemberAt (change.thenMap code) where
  term := Term.named
    { apply := atTerm change code selected selected_at
      natural := by
        intro d e parameter sub
        let actual := atTerm change code selected selected_at parameter
        apply (decodedLift change code).ext
        · exact (((current change code).projection.natural actual sub).symm.trans
            (congrArg (fun value => Δ.restrict value sub) (atTerm_base change code selected selected_at parameter))).trans
            (atTerm_base change code selected selected_at (Δ.restrict parameter sub)).symm
        · exact (((decodedMap change code).value.natural actual sub).symm.trans
            (congrArg (fun value => (original code).total.restrict value sub)
              (atTerm_reads change code selected selected_at parameter))).trans
            ((selected.natural parameter sub).trans
              (atTerm_reads change code selected selected_at (Δ.restrict parameter sub)).symm) }
  atParameter := atTerm_base change code selected selected_at

theorem member_reads (parameter : Δ.At d) :
    (decodedMap change code).value.apply ((member change code selected selected_at).term.name.apply parameter) =
      selected.apply parameter :=
  atTerm_reads change code selected selected_at parameter

variable (line : NamedLine Δ (original code).total)
  (line_at : ∀ {d} (parameter : Δ.At d), (line.value parameter).1 =
    Γ.restrict (change.apply parameter) CubeSub.weaken)

include line_at

private theorem endpoint_at (side : Bool) (parameter : Δ.At d) :
    ((line.endpoint side).apply parameter).1 = change.apply parameter := by
  have actual := congrArg (fun value : (original code).total.At d => value.1) (line.end_at parameter side).symm
  exact actual.trans ((congrArg (fun value => Γ.restrict value (CubeSub.close side)) (line_at parameter)).trans
    (restrict_weaken_close Γ (change.apply parameter) side))

def identity : MemberIdentity Δ :=
  let first := member change code (line.endpoint false) (endpoint_at change code line line_at false)
  let next := member change code (line.endpoint true) (endpoint_at change code line line_at true)
  ⟨change.thenMap code, first.term.name, next.term.name, first.atParameter, next.atParameter⟩

private theorem lineEquation (parameter : Δ.At d) :
    (line.value parameter).1 = change.apply (Δ.restrict parameter CubeSub.weaken) :=
  (line_at parameter).trans (change.natural parameter CubeSub.weaken)

def path (parameter : Δ.At d) : (current change code).total.At (d+1) :=
  (decodedLift change code).lift (Δ.restrict parameter CubeSub.weaken)
    (line.value parameter) (lineEquation change code line line_at parameter)

theorem path_at (parameter : Δ.At d) :
    (path change code line line_at parameter).1 = Δ.restrict parameter CubeSub.weaken :=
  (decodedLift change code).lift_parameter (Δ.restrict parameter CubeSub.weaken)
    (line.value parameter) (lineEquation change code line line_at parameter)

theorem path_reads (parameter : Δ.At d) :
    (decodedMap change code).value.apply (path change code line line_at parameter) = line.value parameter :=
  (decodedLift change code).lift_value (Δ.restrict parameter CubeSub.weaken)
    (line.value parameter) (lineEquation change code line line_at parameter)

theorem path_natural (parameter : Δ.At d) (sub : CubeSub d e) :
    (current change code).total.restrict (path change code line line_at parameter) sub.lift =
      path change code line line_at (Δ.restrict parameter sub) := by
  apply (decodedLift change code).ext
  · exact (((current change code).projection.natural (path change code line line_at parameter) sub.lift).symm.trans
        (congrArg (fun value => Δ.restrict value sub.lift) (path_at change code line line_at parameter))).trans
        ((restrict_weaken_lift Δ parameter sub).trans (path_at change code line line_at (Δ.restrict parameter sub)).symm)
  · exact (((decodedMap change code).value.natural (path change code line line_at parameter) sub.lift).symm.trans
        (congrArg (fun value => (original code).total.restrict value sub.lift)
          (path_reads change code line line_at parameter))).trans
        ((line.natural parameter sub).trans (path_reads change code line line_at (Δ.restrict parameter sub)).symm)

theorem path_end (parameter : Δ.At d) (side : Bool) :
    (current change code).total.restrict (path change code line line_at parameter) (CubeSub.close side) =
      ((member change code (line.endpoint side) (endpoint_at change code line line_at side)).term.name.apply parameter) := by
  apply (decodedLift change code).ext
  · exact (((current change code).projection.natural (path change code line line_at parameter) (CubeSub.close side)).symm.trans
        (congrArg (fun value => Δ.restrict value (CubeSub.close side)) (path_at change code line line_at parameter))).trans
        ((restrict_weaken_close Δ parameter side).trans
          (atTerm_base change code (line.endpoint side) (endpoint_at change code line line_at side) parameter).symm)
  · exact (((decodedMap change code).value.natural (path change code line line_at parameter) (CubeSub.close side)).symm.trans
        (congrArg (fun value => (original code).total.restrict value (CubeSub.close side))
          (path_reads change code line line_at parameter))).trans
        ((line.end_at parameter side).trans
          (member_reads change code (line.endpoint side) (endpoint_at change code line line_at side) parameter).symm)

private def largeProof : Map Δ (identity change code line line_at).line.displayed.total where
  apply parameter := ⟨parameter, ⟨path change code line line_at parameter, path_at change code line line_at parameter,
    fun side => by
      cases side
      · exact path_end change code line line_at parameter false
      · exact path_end change code line line_at parameter true⟩⟩
  natural parameter sub := Sigma.ext rfl (PathLine.Member.heq_value rfl (path_natural change code line line_at parameter sub))

def proof : SectionAt (identity change code line line_at).family where
  term := Term.named ((largeProof change code line line_at).thenMap
    (SmallDisplayedPaths.decodeMap (identity change code line line_at).ambient (identity change code line line_at).line))
  atParameter _ := rfl

def smallProof : Synthesized Δ :=
  let meaning := identity change code line line_at
  .member meaning.code (cast (congrArg SectionAt meaning.code_decodes.symm) (proof change code line line_at))

end Lifting

section Names

variable {Γ Δ : Context.{u}}

def largeLine (type : CodeIdentity Γ) (proof : LargePathAt type) : NamedLine Γ russellUniverse.{u} where
  value parameter := (proof.term.name.apply parameter).2.value.2
  natural parameter sub :=
    congrArg (fun value : type.family.total.At _ => value.2.value.2)
      (proof.term.name.natural parameter sub)
  endpoint side := if side then type.next else type.first
  end_at parameter side := by
    let member := (proof.term.name.apply parameter).2
    have ends := congrArg (fun value : type.binder.pointed.total.At _ => value.2) (member.endpoint side)
    cases side
    · exact ends.trans (congrArg type.first.apply (proof.atParameter parameter))
    · exact ends.trans (congrArg type.next.apply (proof.atParameter parameter))

def weaken (change : Map Δ Γ) : Synthesized Γ → Synthesized Δ
  | .code name => .code ⟨change.thenMap name.name, .substitute name.expr (.named change)⟩
  | .member type actual =>
    .member (change.thenMap type) (member change type (change.thenMap actual.term.name)
      fun parameter => actual.atParameter (change.apply parameter))
  | .codePath type proof =>
    let line := (largeLine type proof).substitute change
    .codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩

def boundCodeLine (start : Map Γ russellUniverse.{u}) : NamedLine (Binder.codes start).scope russellUniverse.{u} where
  value input := input.path.2
  natural _ _ := rfl
  endpoint
    | false => (Binder.codes start).forget.thenMap start
    | true => ⟨fun input => input.endpoint.2, fun input sub =>
        congrArg (fun (value : (Binder.codes start).pointed.total.At _) => value.2)
          ((Binder.codes start).endpoint.natural input sub)⟩
  end_at input side := by
    cases side
    · exact congrArg (fun (value : (Binder.codes start).pointed.total.At _) => value.2) input.starts
    · rfl

def boundMemberLine (type : Map Γ russellUniverse.{u}) (start : MemberAt type) :
    NamedLine (Binder.members type start.term.name start.atParameter).scope (original type).total :=
  let binder := Binder.members type start.term.name start.atParameter
  { value := fun input => input.path
    natural := fun _ _ => rfl
    endpoint := fun side => if side then binder.endpoint else binder.forget.thenMap start.term.name
    end_at := fun input side => by
      cases side
      · exact input.starts
      · rfl }

def boundMembers (type : Map Γ russellUniverse.{u}) (start : MemberAt type) :
    Synthesized (Binder.members type start.term.name start.atParameter).scope ×
      Synthesized (Binder.members type start.term.name start.atParameter).scope :=
  let binder := Binder.members type start.term.name start.atParameter
  let line := boundMemberLine type start
  let proof := smallProof binder.forget type line (fun input => input.along)
  let endpoint := member binder.forget type binder.endpoint binder.endpoint_over
  (proof, .member (binder.forget.thenMap type) endpoint)

/-- The scope of the motive supplies the actual bound proof at index zero
    and the actual endpoint at index one, as well as the weakened prefix. -/
def bound : (binder : Binder Γ) → Synthesized binder.scope × Synthesized binder.scope
  | .codes name =>
    let line := boundCodeLine name
    (.codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩,
      .code (Term.named (line.endpoint true)))
  | .members type name atParameter => boundMembers type ⟨Term.named name, atParameter⟩

def extend (binder : Binder Γ) (prior : List (Synthesized Γ)) : List (Synthesized binder.scope) :=
  (bound binder).1 :: (bound binder).2 :: prior.map (weaken binder.forget)

theorem extend_proof (binder : Binder Γ) (prior : List (Synthesized Γ)) :
    (extend binder prior)[0]? = some (bound binder).1 := rfl

theorem extend_endpoint (binder : Binder Γ) (prior : List (Synthesized Γ)) :
    (extend binder prior)[1]? = some (bound binder).2 := rfl

theorem extend_prior (binder : Binder Γ) (prior : List (Synthesized Γ)) (index : Nat) :
    (extend binder prior)[index + 2]? = prior[index]?.map (weaken binder.forget) := by
  simp [extend]

end Names

end NatCubical.Glue.Sections.SignatureLexical
