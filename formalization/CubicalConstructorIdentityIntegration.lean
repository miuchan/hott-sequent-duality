import CubicalSignatureIdentityCompiler
import CubicalInterleavedDecodedConstructors
import CubicalRussellUniverseKan

namespace NatCubical.Glue.Sections.ConstructorIdentityIntegration

open BoundSides (CubeSub)
open SignatureIdentityCompiler

universe u v w m

/-- A uniform cubical line named in an arbitrary context, with both
    endpoints given as maps in that context. -/
structure NamedLine (context : Presheaf.{v}) (family : Presheaf.{u}) where
  value : ∀ {d}, context.At d → family.At (d+1)
  natural : ∀ {d e} (parameter : context.At d) (sub : CubeSub d e),
    family.restrict (value parameter) sub.lift = value (context.restrict parameter sub)
  endpoint : Bool → Map context family
  end_at : ∀ {d} (parameter : context.At d) (side : Bool),
    family.restrict (value parameter) (CubeSub.close side) = (endpoint side).apply parameter

namespace NamedLine

variable {context : Presheaf.{v}} {family : Presheaf.{u}}

def substitute (line : NamedLine context family) {new : Presheaf.{w}} (change : Map new context) :
    NamedLine new family where
  value parameter := line.value (change.apply parameter)
  natural parameter sub := (line.natural (change.apply parameter) sub).trans (congrArg line.value (change.natural parameter sub))
  endpoint side := change.thenMap (line.endpoint side)
  end_at parameter side := line.end_at (change.apply parameter) side

def liftName (name : (representable n).At d) : (representable (n+1)).At (d+1) :=
  Quot.lift (fun sub : CubeSub n d => Quot.mk _ sub.lift) (fun _ _ same => Quot.sound same.lift) name

theorem liftName_restrict (name : (representable n).At d) (sub : CubeSub d e) :
    (representable (n+1)).restrict (liftName name) sub.lift = liftName ((representable n).restrict name sub) := by
  induction name using Quot.ind with
  | mk parameter =>
    change Quot.mk CubeEquivalent (parameter.lift.thenDo sub.lift) =
      Quot.mk CubeEquivalent ((parameter.thenDo sub).lift)
    rw [CubeSub.lift_compose]

theorem liftName_endpoint (name : (representable n).At d) (side : Bool) :
    (representable (n+1)).restrict (liftName name) (CubeSub.close side) =
      (cubeMap (CubeSub.close side : CubeSub (n+1) n)).apply name := by
  induction name using Quot.ind with
  | mk parameter =>
    change Quot.mk CubeEquivalent (parameter.lift.thenDo (CubeSub.close side)) =
      Quot.mk CubeEquivalent ((CubeSub.close side).thenDo parameter)
    rw [CubeSub.lift_close]

/-- The actual representable cell is converted to a whole natural line
    by lifting the supplying cube name, with no reselection of endpoints. -/
def ofMap (path : Map (representable (n+1)) family) (parameters : Map context (representable n)) :
    NamedLine context family where
  value parameter := path.apply (liftName (parameters.apply parameter))
  natural parameter sub := (path.natural _ sub.lift).trans
    (congrArg path.apply ((liftName_restrict _ sub).trans
      (congrArg liftName (parameters.natural parameter sub))))
  endpoint side := parameters.thenMap ((cubeMap (CubeSub.close side : CubeSub (n+1) n)).thenMap path)
  end_at parameter side := (path.natural _ (CubeSub.close side)).trans
    (congrArg path.apply (liftName_endpoint (parameters.apply parameter) side))

theorem ofMap_substitute {new : Presheaf.{w}} (path : Map (representable (n+1)) family)
    (parameters : Map context (representable n)) (change : Map new context) :
    (ofMap path parameters).substitute change = ofMap path (change.thenMap parameters) := rfl

theorem endpoint_from_written (path : Map (representable (n+1)) family) (parameters : Map context (representable n))
    (side : Bool) (value : family.At n)
    (written : (cubeMap (CubeSub.close side : CubeSub (n+1) n)).thenMap path = nameMap value) :
    (ofMap path parameters).endpoint side = parameters.thenMap (nameMap value) :=
  congrArg parameters.thenMap written

end NamedLine

namespace NamedLine

variable {Γ : Context.{u}} (line : NamedLine Γ russellUniverse.{u})

def codeIdentity : CodeIdentity Γ :=
  ⟨line.endpoint false, line.endpoint true⟩

/-- The uniform line of actual interpreted codes is a section of the
    formed universe identity type. -/
def codeProof : Map Γ line.codeIdentity.family.total where
  apply parameter :=
    ⟨parameter, ⟨⟨Γ.restrict parameter CubeSub.weaken, line.value parameter⟩, rfl, fun side => by
      cases side
      · exact Sigma.ext (restrict_weaken_close Γ parameter false) (heq_of_eq (line.end_at parameter false))
      · exact Sigma.ext (restrict_weaken_close Γ parameter true) (heq_of_eq (line.end_at parameter true))⟩⟩
  natural parameter sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    (Sigma.ext (restrict_weaken_lift Γ parameter sub) (heq_of_eq (line.natural parameter sub))))

def codeArguments : Arguments line.codeIdentity.binder :=
  line.codeIdentity.arguments line.codeProof (fun _ => rfl)

def codeJ (motive : MotiveJudgement line.codeIdentity.binder)
    (body : Expr motive.code) (method : Expr motive.method) :
    Expr (motive.elimination line.codeArguments) :=
  Expr.codeJ line.codeIdentity motive (fun _ => rfl) body method (.named line.codeIdentity.endpoint) (.named line.codeProof)

theorem codeJ_at (motive : MotiveJudgement line.codeIdentity.binder)
    (body : Expr motive.code) (method : Expr motive.method) (parameter : Γ.At d) :
    ((line.codeJ motive body method).compile.code.execute.apply parameter).1 =
      line.codeArguments.identity.apply parameter :=
  Expr.execute_eliminate_at motive line.codeArguments (line.codeJ motive body method) parameter

end NamedLine

namespace NamedLine

variable {context : Presheaf.{v}} {family : Presheaf.{u}} {target : Presheaf.{w}}

def map (line : NamedLine context family) (function : Map family target) : NamedLine context target where
  value parameter := function.apply (line.value parameter)
  natural parameter sub := (function.natural _ sub.lift).trans (congrArg function.apply (line.natural parameter sub))
  endpoint side := (line.endpoint side).thenMap function
  end_at parameter side := (function.natural _ (CubeSub.close side)).trans
    (congrArg function.apply (line.end_at parameter side))

theorem map_substitute (line : NamedLine context family) (function : Map family target)
    {new : Presheaf.{m}} (change : Map new context) :
    (line.map function).substitute change = (line.substitute change).map function := rfl

end NamedLine

namespace MemberInput

variable {Γ : Context.{u}} (ambient : Fibrant.{0,u} Russell.terminalContext)

def terminalMap (Γ : Context.{u}) : Map Γ Russell.terminalContext :=
  ⟨fun _ => (), fun _ _ => rfl⟩

def typeCode (Γ : Context.{u}) : Map Γ russellUniverse.{u} :=
  (ambient.reindex (terminalMap Γ)).classify

abbrev memberDisplay := (Russell.decodeFibrant (typeCode ambient Γ)).family

theorem local_agrees : ambient.family.reindex (terminalMap Γ) = memberDisplay (Γ := Γ) ambient :=
  (congrArg Fibrant.family (Russell.decodeFibrant_classify (ambient.reindex (terminalMap Γ)))).symm

def realized : FamilyMap (memberDisplay (Γ := Γ) ambient).projection ambient.family.projection (terminalMap Γ) :=
  ambient.family.realizedMap (terminalMap Γ) (local_agrees ambient)

def lifts : (realized (Γ := Γ) ambient).Lift :=
  ambient.family.realizedLift (terminalMap Γ) (local_agrees ambient)

/-- In a realization of the constructor sort by a small fibrant type,
    the interpreted endpoints are actual terms of the decoded type. -/
def memberTerm (name : Map Γ ambient.family.total) : Map Γ (memberDisplay (Γ := Γ) ambient).total where
  apply parameter := (lifts ambient).lift parameter (name.apply parameter) (Unit.ext _ _)
  natural parameter sub := by
    let old := lifts (Γ := Γ) ambient
    let projected := realized (Γ := Γ) ambient
    let oldValue := old.lift parameter (name.apply parameter) (Unit.ext _ _)
    apply old.ext
    · exact (((memberDisplay ambient).projection.natural oldValue sub).symm.trans
          (congrArg (fun value => Γ.restrict value sub) (old.lift_parameter parameter _ _))).trans
          (old.lift_parameter (Γ.restrict parameter sub) _ _).symm
    · exact ((projected.value.natural oldValue sub).symm.trans
          (congrArg (fun value => ambient.family.total.restrict value sub) (old.lift_value parameter _ _))).trans
          ((name.natural parameter sub).trans (old.lift_value (Γ.restrict parameter sub) _ _).symm)

theorem memberTerm_at (name : Map Γ ambient.family.total) (parameter : Γ.At d) :
    ((memberTerm ambient name).apply parameter).1 = parameter :=
  (lifts (Γ := Γ) ambient).lift_parameter parameter (name.apply parameter) (Unit.ext _ _)

theorem memberTerm_reads (name : Map Γ ambient.family.total) (parameter : Γ.At d) :
    (realized ambient).value.apply ((memberTerm ambient name).apply parameter) = name.apply parameter :=
  (lifts (Γ := Γ) ambient).lift_value parameter (name.apply parameter) (Unit.ext _ _)

variable (line : NamedLine Γ ambient.family.total)

def identity : MemberIdentity Γ :=
  ⟨typeCode ambient Γ, memberTerm ambient (line.endpoint false), memberTerm ambient (line.endpoint true),
    memberTerm_at ambient (line.endpoint false), memberTerm_at ambient (line.endpoint true)⟩

def liftedLine (parameter : Γ.At d) : (memberDisplay (Γ := Γ) ambient).total.At (d+1) :=
  (lifts ambient).lift (Γ.restrict parameter CubeSub.weaken) (line.value parameter) (Unit.ext _ _)

theorem liftedLine_at (parameter : Γ.At d) :
    (liftedLine ambient line parameter).1 = Γ.restrict parameter CubeSub.weaken :=
  (lifts (Γ := Γ) ambient).lift_parameter (Γ.restrict parameter CubeSub.weaken) (line.value parameter) (Unit.ext _ _)

theorem liftedLine_reads (parameter : Γ.At d) :
    (realized ambient).value.apply (liftedLine ambient line parameter) = line.value parameter :=
  (lifts (Γ := Γ) ambient).lift_value (Γ.restrict parameter CubeSub.weaken) (line.value parameter) (Unit.ext _ _)

theorem liftedLine_natural (parameter : Γ.At d) (sub : CubeSub d e) :
    (memberDisplay ambient).total.restrict (liftedLine ambient line parameter) sub.lift =
      liftedLine ambient line (Γ.restrict parameter sub) := by
  apply (lifts (Γ := Γ) ambient).ext
  · exact (((memberDisplay ambient).projection.natural (liftedLine ambient line parameter) sub.lift).symm.trans
        (congrArg (fun value => Γ.restrict value sub.lift) (liftedLine_at ambient line parameter))).trans
        ((restrict_weaken_lift Γ parameter sub).trans (liftedLine_at ambient line (Γ.restrict parameter sub)).symm)
  · exact (((realized ambient).value.natural (liftedLine ambient line parameter) sub.lift).symm.trans
        (congrArg (fun value => ambient.family.total.restrict value sub.lift)
          (liftedLine_reads ambient line parameter))).trans
        ((line.natural parameter sub).trans (liftedLine_reads ambient line (Γ.restrict parameter sub)).symm)

theorem liftedLine_end (parameter : Γ.At d) (side : Bool) :
    (memberDisplay ambient).total.restrict (liftedLine ambient line parameter) (CubeSub.close side) =
      (memberTerm ambient (line.endpoint side)).apply parameter := by
  apply (lifts (Γ := Γ) ambient).ext
  · exact (((memberDisplay ambient).projection.natural (liftedLine ambient line parameter) (CubeSub.close side)).symm.trans
        (congrArg (fun value => Γ.restrict value (CubeSub.close side)) (liftedLine_at ambient line parameter))).trans
        ((restrict_weaken_close Γ parameter side).trans (memberTerm_at ambient (line.endpoint side) parameter).symm)
  · exact (((realized ambient).value.natural (liftedLine ambient line parameter) (CubeSub.close side)).symm.trans
        (congrArg (fun value => ambient.family.total.restrict value (CubeSub.close side))
          (liftedLine_reads ambient line parameter))).trans
        ((line.end_at parameter side).trans (memberTerm_reads ambient (line.endpoint side) parameter).symm)

private def proofLarge : Map Γ (identity ambient line).line.displayed.total where
  apply parameter := ⟨parameter, ⟨liftedLine ambient line parameter, liftedLine_at ambient line parameter, fun side => by
    cases side
    · exact liftedLine_end ambient line parameter false
    · exact liftedLine_end ambient line parameter true⟩⟩
  natural parameter sub := Sigma.ext rfl (PathLine.Member.heq_value rfl (liftedLine_natural ambient line parameter sub))

def proofTerm : Map Γ (identity ambient line).family.family.total :=
  (proofLarge ambient line).thenMap (SmallDisplayedPaths.decodeMap (identity ambient line).ambient (identity ambient line).line)

def compileJ (motive : MotiveJudgement (identity ambient line).binder)
    (body : Expr motive.code) (method : Expr motive.method) :
    Expr (motive.elimination ((identity ambient line).arguments (proofTerm ambient line) (fun _ => rfl))) :=
  Expr.memberJ (identity ambient line) motive (fun _ => rfl) body method
    (.named (identity ambient line).next) (.named (proofTerm ambient line))

theorem typeCode_substitute {new : Context.{u}} (change : Map new Γ) :
    change.thenMap (typeCode ambient Γ) = typeCode ambient new := by
  apply Map.equal_of_apply_eq
  intro d parameter
  change ((ambient.reindex (terminalMap Γ)).reindex (nameMap (change.apply parameter))) =
    ((ambient.reindex (terminalMap new)).reindex (nameMap parameter))
  rw [ambient.reindex_compose, ambient.reindex_compose]
  rfl

end MemberInput

namespace Canonical

open NatCubical.Glue.Sections.PrincipalMatching
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  (chain : DiagramChain.{m,m,m,m} S J) {sig : Signature J}
  (written : sig.Presentation) (base : Diagram.{m,m,m} J)

noncomputable abbrev diagram :=
  (((written.lower chain).canonicalTheory (written.domains.seed chain base)).canonicalChain
    (written.domains.seed chain base)).colimit

/-- An actual generated identity operation at its actual row determines
    one uniform line under every generalized parameter name. -/
noncomputable def rowLine {context : Presheaf.{v}} (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map context (representable (written.dimension name))) :
    NamedLine context ((diagram chain written base).carrier (sig.head (written.cell name)).sort) :=
  NamedLine.ofMap ((written.identity name).name ((written.model chain base).output row)) parameters

theorem rowLine_endpoint {context : Presheaf.{v}} (typed : written.Typed chain) (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map context (representable (written.dimension name))) (side : Bool)
    {value} (evaluated : DemandTerm.Eval (written.model chain base) (fun slot => (written.model chain base).input row slot)
      (((written.identity name).endpoint side).lower chain) value) :
    (rowLine chain written base name row parameters).endpoint side = parameters.thenMap (nameMap value) :=
  NamedLine.endpoint_from_written _ parameters side value
    (written.canonical_named_endpoint chain base typed name side row evaluated)

theorem rowLine_substitute {context : Presheaf.{v}} {new : Presheaf.{w}} (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map context (representable (written.dimension name))) (change : Map new context) :
    (rowLine chain written base name row parameters).substitute change =
      rowLine chain written base name row (change.thenMap parameters) := rfl

variable {Γ : Context.{u}}

/-- A Russell interpretation of the generated result sort carries the
    actual constructor line into a term of universe identity, ready for J. -/
noncomputable def codeLine (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) russellUniverse.{u}) :
    NamedLine Γ russellUniverse.{u} :=
  (rowLine chain written base name row parameters).map interpret

theorem codeLine_endpoint (typed : written.Typed chain) (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) russellUniverse.{u})
    (side : Bool) {value} (evaluated : DemandTerm.Eval (written.model chain base)
      (fun slot => (written.model chain base).input row slot)
      (((written.identity name).endpoint side).lower chain) value) :
    (codeLine chain written base name row parameters interpret).endpoint side =
      (parameters.thenMap (nameMap value)).thenMap interpret :=
  congrArg (fun endpoint => endpoint.thenMap interpret)
    (rowLine_endpoint chain written base typed name row parameters side evaluated)

variable {new : Context.{u}}

theorem codeLine_substitute (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) russellUniverse.{u})
    (change : Map new Γ) :
    (codeLine chain written base name row parameters interpret).substitute change =
      codeLine chain written base name row (change.thenMap parameters) interpret := rfl

/-- A constructor interpretation in a small chosen-Kan carrier
    supplies a checked member identity term in the named context. -/
noncomputable def memberLine (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (ambient : Fibrant.{0,u} Russell.terminalContext)
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) ambient.family.total) :
    NamedLine Γ ambient.family.total :=
  (rowLine chain written base name row parameters).map interpret

theorem memberLine_endpoint (typed : written.Typed chain) (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (ambient : Fibrant.{0,u} Russell.terminalContext)
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) ambient.family.total)
    (side : Bool) {value} (evaluated : DemandTerm.Eval (written.model chain base)
      (fun slot => (written.model chain base).input row slot)
      (((written.identity name).endpoint side).lower chain) value) :
    (memberLine chain written base name row parameters ambient interpret).endpoint side =
      (parameters.thenMap (nameMap value)).thenMap interpret :=
  congrArg (fun endpoint => endpoint.thenMap interpret)
    (rowLine_endpoint chain written base typed name row parameters side evaluated)

theorem memberLine_substitute (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (ambient : Fibrant.{0,u} Russell.terminalContext)
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) ambient.family.total)
    (change : Map new Γ) :
    (memberLine chain written base name row parameters ambient interpret).substitute change =
      memberLine chain written base name row (change.thenMap parameters) ambient interpret := rfl

noncomputable def codeJ (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) russellUniverse.{u})
    (motive : MotiveJudgement (codeLine chain written base name row parameters interpret).codeIdentity.binder)
    (body : Expr motive.code) (method : Expr motive.method) :
    Expr (motive.elimination (codeLine chain written base name row parameters interpret).codeArguments) :=
  (codeLine chain written base name row parameters interpret).codeJ motive body method

noncomputable def memberJ (name : written.Identity)
    (row : (written.model chain base).Row (written.cell name))
    (parameters : Map Γ (representable (written.dimension name)))
    (ambient : Fibrant.{0,u} Russell.terminalContext)
    (interpret : Map ((diagram chain written base).carrier (sig.head (written.cell name)).sort) ambient.family.total)
    (motive : MotiveJudgement (MemberInput.identity ambient
      (memberLine chain written base name row parameters ambient interpret)).binder)
    (body : Expr motive.code) (method : Expr motive.method) :
    let line := memberLine chain written base name row parameters ambient interpret
    Expr (motive.elimination ((MemberInput.identity ambient line).arguments (MemberInput.proofTerm ambient line) (fun _ => rfl))) :=
  MemberInput.compileJ ambient (memberLine chain written base name row parameters ambient interpret) motive body method

end Canonical

namespace Interleaved

open NatCubical.Glue.Sections.PrincipalMatching
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} (chain : DiagramChain.{m,m,m,m} S J)
  {signature : InterleavedSignature J} (rules : signature.Rules) (base : Diagram.{m,m,m} J)

/-- With interleaved declarations, the canonical identity line still
    has the result sort written at the original operation instance. -/
noncomputable def rowLine {context : Presheaf.{v}} (name : rules.Identity)
    (row : (rules.lower.model chain base).Row (rules.lower.cell name))
    (parameters : Map context (representable (rules.dimension name))) :
    NamedLine context ((Canonical.diagram chain rules.lower base).carrier (signature.head (rules.cell name)).sort) :=
  (congrArg Head.sort (signature.head_lower (rules.cell name))) ▸
    Canonical.rowLine chain rules.lower base name row parameters

end Interleaved

section Pullback

open BasedIdentity

variable {Γ Δ : Context.{u}} {pointed : PointedFamily.{u+1,u+1} Γ} (change : Map Δ Γ)

/-- Lift an actual based path in the stated fibre to the new context.
    The whole old path is carried along, with its start and position. -/
def liftArgument (parameter : Δ.At d) (argument : pointed.Based d)
    (parameter_eq : argument.parameter = change.apply parameter) : (pointed.reindex change).Based d where
  parameter := parameter
  path := ⟨(Δ.restrict parameter CubeSub.weaken, argument.path),
    argument.along.trans
      ((congrArg (fun value => Γ.restrict value CubeSub.weaken) parameter_eq).trans (change.natural parameter _))⟩
  along := rfl
  starts := Subtype.ext (Prod.ext (restrict_weaken_close Δ parameter false)
    (argument.starts.trans (congrArg pointed.point.apply parameter_eq)))

theorem liftArgument_reads (parameter : Δ.At d) (argument : pointed.Based d)
    (parameter_eq : argument.parameter = change.apply parameter) :
    (pointed.reindexMap change).basedMap.apply (liftArgument change parameter argument parameter_eq) = argument :=
  PointedFamily.Based.equal parameter_eq.symm rfl

end Pullback

section CompiledBoundaries

variable {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)

/-- The proof compiled by the identity source language is itself a
    reusable boundary line, with the actual evaluated endpoints. -/
def betaBoundary (body : Expr motive.code) (method : Expr motive.method) :
    NamedLine Γ motive.family.family.total where
  value parameter := motive.betaLineValue ((Expr.computation motive body method).compile.code.execute.apply parameter)
  natural parameter sub := by
    have reads := (Expr.computation motive body method).compile.exactName
    rw [reads]
    exact (congrArg (fun value => motive.family.family.total.restrict value sub.lift)
      (motive.computation_line parameter)).trans
      ((motive.decoded.motive.beta_natural parameter sub).trans
        (motive.computation_line (Γ.restrict parameter sub)).symm)
  endpoint side := if side then motive.method else motive.elimination (Arguments.reflexivity binder)
  end_at parameter side := by
    have ends := Expr.execute_beta_ends motive (Expr.computation motive body method) parameter
    cases side
    · exact ends.1
    · exact ends.2

theorem betaBoundary_substituted_at {new : Context.{u}} (body : Expr motive.code) (method : Expr motive.method)
    {change : Map new Γ} (entries : Expr change) (parameter : new.At d) :
    motive.betaLineValue ((Expr.substitute (Expr.computation motive body method) entries).compile.code.execute.apply parameter) =
      ((betaBoundary motive body method).substitute change).value parameter := by
  rw [Expr.execute_substitute]
  exact congrArg (fun arg : Map new Γ => (betaBoundary motive body method).value (arg.apply parameter))
    entries.compile.exactName

/-- Contextual substitution reindexes the chosen result family itself,
    together with the code whose decoding gives that family. -/
theorem resultType_substituted {new : Context.{u}} (arguments : Arguments binder) (change : Map new Γ) :
    (motive.family.reindex arguments.identity).reindex change =
      Russell.decodeFibrant (change.thenMap (motive.atArguments arguments.identity)) :=
  (congrArg (fun family => family.reindex change) (Expr.result_type motive arguments)).trans
    ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose
      (motive.atArguments arguments.identity) change)

/-- Executing the substituted syntax agrees with recomputing J using
    the genuinely pulled-back family and the lifted actual path. -/
theorem execute_eliminate_substituted {new : Context.{u}} (arguments : Arguments binder)
    (term : Expr (motive.elimination arguments)) {change : Map new Γ}
    (entries : Expr change) (parameter : new.At d) :
    let argument := arguments.identity.apply (change.apply parameter)
    let lifted := liftArgument change parameter argument (arguments.parameter_at (change.apply parameter))
    (motive.decoded.motive.reindexMap change).values.value.apply
        ((motive.decoded.motive.reindex change).eliminate lifted) =
      (Expr.substitute term entries).compile.code.execute.apply parameter := by
  dsimp only
  refine (motive.decoded.motive.eliminate_reindex change _).trans ?_
  refine (congrArg motive.decoded.motive.eliminate (liftArgument_reads change parameter _ _)).trans ?_
  exact (congrArg (fun result => result.apply parameter) (Expr.substitute term entries).compile.exactName).symm

theorem execute_beta_substituted_project {new : Context.{u}} (body : Expr motive.code) (method : Expr motive.method)
    {change : Map new Γ} (entries : Expr change) (parameter : new.At d) :
    (motive.decoded.motive.reindexMap change).values.value.apply
      ((motive.decoded.motive.reindex change).beta parameter) =
      motive.betaLineValue ((Expr.substitute (Expr.computation motive body method) entries).compile.code.execute.apply parameter) :=
  (motive.decoded.motive.beta_reindex change parameter).trans
    ((motive.computation_line (change.apply parameter)).symm.trans
      (congrArg (fun result => motive.betaLineValue (result.apply parameter))
        (Expr.substitute (Expr.computation motive body method) entries).compile.exactName).symm)

end CompiledBoundaries

end NatCubical.Glue.Sections.ConstructorIdentityIntegration
