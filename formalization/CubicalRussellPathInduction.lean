import CubicalBasedPathInduction
import CubicalRussellDecoding
import CubicalPrincipalMatchingDecodedConstructors

namespace NatCubical.Glue.Sections.BasedIdentity

open BoundSides (CubeSub)

universe u v w t r

namespace PointedFamily

/-- A varying point of a constant presheaf family over the external context. -/
abbrev constant {context : Presheaf.{v}} {family : Presheaf.{u}} (point : Map context family) :
    PointedFamily.{max u v,v} context :=
  let display : Displayed.{v,u} context :=
    { fibre := fun {d} _ => family.At d
      restrict := fun value sub => family.restrict value sub
      identity := fun value => heq_of_eq (family.identity value)
      compose := fun value first next => heq_of_eq (family.compose value first next)
      congruent := by
        intro d e parameter value first next same
        exact heq_of_eq (family.congruent value same) }
  { total := display.total
    over := display.projection
    point := ⟨fun argument => ⟨argument, point.apply argument⟩,
      fun argument sub => Sigma.ext rfl (heq_of_eq (point.natural argument sub))⟩
    atPoint := fun _ => rfl }

variable {context : Presheaf.{v}} {family : Presheaf.{u}} (point : Map context family)

def constantPath (parameter : context.At d) (path : family.At (d+1))
    (starts : family.restrict path (CubeSub.close false) = point.apply parameter) :
    (constant point).Based d where
  parameter := parameter
  path := ⟨context.restrict parameter CubeSub.weaken, path⟩
  along := rfl
  starts := Sigma.ext (restrict_weaken_close context parameter false) (heq_of_eq starts)

theorem constantPath_restrict (parameter : context.At d) (path : family.At (d+1))
    (starts : family.restrict path (CubeSub.close false) = point.apply parameter) (sub : CubeSub d e) :
    (constant point).based.restrict (constantPath point parameter path starts) sub =
      constantPath point (context.restrict parameter sub) (family.restrict path sub.lift) (by
        rw [← Box.end_restrict, starts, point.natural]) := by
  exact Based.equal rfl (Sigma.ext (restrict_weaken_lift context parameter sub) HEq.rfl)

theorem constantPath_endpoint (parameter : context.At d) (path : family.At (d+1))
    (starts : family.restrict path (CubeSub.close false) = point.apply parameter) :
    (constantPath point parameter path starts).endpoint.2 = family.restrict path (CubeSub.close true) :=
  rfl

theorem constantPath_ext (input : (constant point).Based d) :
    ∃ starts : family.restrict input.path.2 (CubeSub.close false) = point.apply input.parameter,
      constantPath point input.parameter input.path.2 starts = input := by
  refine ⟨congrArg (fun (value : (constant point).total.At d) => value.2) input.starts, ?_⟩
  exact Based.equal rfl (Sigma.ext input.along.symm HEq.rfl)

/-- The branch at the fixed endpoint of a decoded type is an actual
    natural section of its Russell interpretation. -/
def forMembers (types : Map context russellUniverse.{u})
    (start : Map context (Russell.decodeFibrant types).family.total)
    (overStart : ∀ {d} (parameter : context.At d), (start.apply parameter).1 = parameter) :
    PointedFamily.{max v u,v} context where
  total := (Russell.decodeFibrant types).family.total
  over := (Russell.decodeFibrant types).family.projection
  point := start
  atPoint := overStart

/-- A fixed Russell code may vary arbitrarily over the context. The
    identity being eliminated is an actual line of Russell codes. -/
abbrev forCodes (start : Map context russellUniverse.{u}) : PointedFamily.{max (u+1) v,v} context :=
  constant start

section Representable

variable {d : Nat}

theorem namedEndpoint (line : Map (representable (d+1)) family) (side : Bool) :
    family.restrict (line.apply (genericCube (d+1))) (CubeSub.close side) =
      ((cubeMap (CubeSub.close side : CubeSub (d+1) d)).thenMap line).apply (genericCube d) := by
  exact (line.natural (genericCube (d+1)) (CubeSub.close side)).trans
    (congrArg line.apply (nameMap_generic (context := representable (d+1))
      (Quot.mk _ (CubeSub.close side : CubeSub (d+1) d))).symm)

/-- A natural representable cell with an evaluated lower endpoint is
    an admissible input to the actual based eliminator. -/
def namedBased (line : Map (representable (d+1)) family) (start : family.At d)
    (lower : ((cubeMap (CubeSub.close false : CubeSub (d+1) d)).thenMap line) = nameMap start) :
    (constant (nameMap start)).Based d :=
  constantPath (nameMap start) (genericCube d) (line.apply (genericCube (d+1)))
    ((namedEndpoint line false).trans (congrArg (fun map => map.apply (genericCube d)) lower))

theorem namedBased_endpoint (line : Map (representable (d+1)) family) (start finish : family.At d)
    (lower : ((cubeMap (CubeSub.close false : CubeSub (d+1) d)).thenMap line) = nameMap start)
    (upper : ((cubeMap (CubeSub.close true : CubeSub (d+1) d)).thenMap line) = nameMap finish) :
    (namedBased line start lower).endpoint.2 = finish :=
  (namedEndpoint line true).trans
    ((congrArg (fun map => map.apply (genericCube d)) upper).trans (nameMap_generic finish))

end Representable

end PointedFamily

/-- An actual Russell code for the motive, with a method in its decoded
    displayed type at reflexivity. -/
structure CodedMotive {context : Presheaf.{v}} (data : PointedFamily.{u,v} context) where
  codes : Map data.based russellUniverse.{w}
  method : Map context (Russell.decodeFibrant codes).family.total
  overMethod : ∀ {d} (parameter : context.At d), (method.apply parameter).1 = data.reflValue parameter

namespace CodedMotive

variable {context : Presheaf.{v}} {data : PointedFamily.{u,v} context} (coded : CodedMotive.{u,v,w} data)

abbrev displayed := (Russell.decodeFibrant coded.codes).family

def motive : Motive.{u,v,max (max u v) w} data where
  total := coded.displayed.total
  over := coded.displayed.projection
  kan := (Russell.decodeFibrant coded.codes).kan
  method := coded.method
  atMethod := coded.overMethod

/-- Changing the contextual motive code retains the pulled-back
    displayed family together with its chosen Kan composition. -/
theorem decode_substitute {replacement : Presheaf.{t}} (change : Map replacement data.based) :
    (Russell.decodeFibrant coded.codes).reindex change = Russell.decodeFibrant (change.thenMap coded.codes) :=
  (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{w+1,w} russellUniverse.{w}).reindex_compose coded.codes change

def value (input : data.Based d) : coded.displayed.fibre input :=
  cast (congrArg coded.displayed.fibre (coded.motive.eliminate_at input)) (coded.motive.eliminate input).2

theorem value_congr {first next : data.Based d} (same : first = next) :
    HEq (coded.value first) (coded.value next) := by
  subst next
  rfl

private theorem heq_cast {A B : Type w} (same : A = B) (value : A) : HEq value (cast same value) := by
  cases same
  rfl

theorem value_pair (input : data.Based d) : coded.motive.eliminate input = ⟨input, coded.value input⟩ :=
  Sigma.ext (coded.motive.eliminate_at input) (heq_cast _ _)

theorem value_natural (input : data.Based d) (sub : CubeSub d e) :
    HEq (coded.displayed.restrict (coded.value input) sub) (coded.value (data.based.restrict input sub)) := by
  have same := (((congrArg (fun value => coded.displayed.total.restrict value sub)
    (coded.value_pair input)).symm.trans (coded.motive.eliminate_natural input sub)).trans
    (coded.value_pair (data.based.restrict input sub)))
  exact (Sigma.mk.inj same).2

/-- The actual propositional beta at the original motive code. -/
def beta (parameter : context.At d) : coded.motive.betaLine.Member parameter :=
  coded.motive.betaMember parameter

theorem beta_natural (parameter : context.At d) (sub : CubeSub d e) :
    (coded.beta parameter).restrict sub = coded.beta (context.restrict parameter sub) :=
  coded.motive.betaMember_natural parameter sub

/-- Pointwise evaluation of an arbitrary named path-context substitution
    is compatible with the bare path eliminator. -/
def instantiate {external : Presheaf.{t}} (arguments : Map external data.based) :
    Map external coded.displayed.total :=
  arguments.thenMap coded.motive.eliminateMap

theorem instantiate_at {external : Presheaf.{t}} (arguments : Map external data.based)
    (parameter : external.At d) :
    ((coded.instantiate arguments).apply parameter).1 = arguments.apply parameter :=
  coded.motive.eliminate_at (arguments.apply parameter)

theorem instantiate_substitute {external : Presheaf.{t}} {replacement : Presheaf.{r}}
    (arguments : Map external data.based) (change : Map replacement external) :
    change.thenMap (coded.instantiate arguments) = coded.instantiate (change.thenMap arguments) :=
  Map.equal_of_apply_eq (fun _ => rfl)

end CodedMotive

namespace RussellCodePath

variable {context : Presheaf.{v}} (start : Map context russellUniverse.{u})
  (coded : CodedMotive.{max (u+1) v,v,w} (PointedFamily.forCodes start))

/-- The code eliminator reads the actual code path and its moving endpoint. -/
def eliminate (parameter : context.At d) (path : RussellCode.{u} (d+1))
    (begins : russellUniverse.restrict path (CubeSub.close false) = start.apply parameter) :
    coded.displayed.fibre (PointedFamily.constantPath start parameter path begins) :=
  coded.value (PointedFamily.constantPath start parameter path begins)

theorem eliminate_natural (parameter : context.At d) (path : RussellCode.{u} (d+1))
    (begins : russellUniverse.restrict path (CubeSub.close false) = start.apply parameter) (sub : CubeSub d e) :
    HEq (coded.displayed.restrict (eliminate start coded parameter path begins) sub)
      (eliminate start coded (context.restrict parameter sub) (russellUniverse.restrict path sub.lift)
        (((Box.end_restrict (context := russellUniverse) path sub false).symm.trans
          (congrArg (fun value => russellUniverse.restrict value sub) begins)).trans
          (start.natural parameter sub))) := by
  exact (coded.value_natural _ sub).trans
    (coded.value_congr (PointedFamily.constantPath_restrict start parameter path begins sub))

theorem beta_endpoints (parameter : context.At d) :
    coded.displayed.total.restrict (coded.beta parameter).value (CubeSub.close false) =
      coded.motive.eliminate ((PointedFamily.forCodes start).reflValue parameter) ∧
    coded.displayed.total.restrict (coded.beta parameter).value (CubeSub.close true) =
      coded.method.apply parameter :=
  ⟨coded.motive.beta_lower parameter, coded.motive.beta_upper parameter⟩

end RussellCodePath

namespace DecodedConstructor

open NatCubical.Glue.Sections.PrincipalMatching
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

variable {J : SortCategory.{u,u}} {S : DirectedStages.{u}} (chain : DiagramChain.{u,u,u,u} S J)
  {sig : Signature J} (written : sig.Presentation) (base : Diagram.{u,u,u} J)

/-- The actual cell generated by the decoded constructor compiler can
    be used directly as a based identity input, with its written ends. -/
noncomputable def basedInput (typed : written.Typed chain)
    (name : written.Identity) (row : (written.model chain base).Row (written.cell name))
    {start} (first : DemandTerm.Eval (written.model chain base)
      (fun slot => (written.model chain base).input row slot)
      (((written.identity name).endpoint false).lower chain) start) :=
  PointedFamily.namedBased ((written.identity name).name ((written.model chain base).output row)) start
    (written.canonical_named_endpoint chain base typed name false row first)

theorem basedInput_endpoint (typed : written.Typed chain)
    (name : written.Identity) (row : (written.model chain base).Row (written.cell name))
    {start finish} (first : DemandTerm.Eval (written.model chain base)
      (fun slot => (written.model chain base).input row slot)
      (((written.identity name).endpoint false).lower chain) start)
    (second : DemandTerm.Eval (written.model chain base)
      (fun slot => (written.model chain base).input row slot)
      (((written.identity name).endpoint true).lower chain) finish) :
    (basedInput chain written base typed name row first).endpoint.2 = finish :=
  PointedFamily.namedBased_endpoint _ _ _
    (written.canonical_named_endpoint chain base typed name false row first)
    (written.canonical_named_endpoint chain base typed name true row second)

end DecodedConstructor

end NatCubical.Glue.Sections.BasedIdentity
