import CubicalSignatureBindingRuleComparison

namespace NatCubical.Glue.Sections.SignatureBindingSyntaxComparison

open SignatureIdentityCompiler (Context)
open SignatureLargeFormations (Formed)
open SignatureBindingRuleComparison (Head TermRule)
open SignatureDeclarationTelescope (Telescope)

universe u v w

/-- Each symbol retains its complete dependent argument telescope
and the result formed over that telescope. -/
structure Presentation (Name : Type v) where
  arguments : Name → Context.{u}
  result : (name : Name) → Formed (arguments name)

variable {Name : Type v} {p : Presentation.{u,v} Name}

def Presentation.ofTelescopes {Local : Context.{u} → Type w} (base : Name → Context.{u})
    (arguments : (name : Name) → Telescope Local (base name))
    (result : (name : Name) → Formed (arguments name).total) : Presentation Name :=
  ⟨fun name => (arguments name).total, result⟩

inductive Terms (p : Presentation.{u,v} Name) : Context.{u} → Context.{u} → Type (max (u+2) v) where
  | host {X Y : Context.{u}} (value : Map X Y) : Terms p X Y
  | subst {X Y Z : Context.{u}} : Terms p Y Z → Terms p X Y → Terms p X Z
  | apply {X : Context.{u}} (name : Name) : Terms p X (p.arguments name) → Terms p X (p.result name).total

inductive Sequents (p : Presentation.{u,v} Name) : Context.{u} → Context.{u} → Type (max (u+2) v) where
  | host {X Y : Context.{u}} (value : Map X Y) : Sequents p X Y
  | cut {X Y Z : Context.{u}} : Sequents p Y Z → Sequents p X Y → Sequents p X Z
  | head (name : Name) : Sequents p (p.arguments name) (p.result name).total

namespace Terms

def compile : ∀ {X Y : Context.{u}}, Terms p X Y → Sequents p X Y
  | _, _, .host value => .host value
  | _, _, .subst body tuple => .cut body.compile tuple.compile
  | _, _, .apply name tuple => .cut (.head name) tuple.compile

def execute (model : (name : Name) → TermRule (p.result name)) : ∀ {X Y : Context.{u}}, Terms p X Y → Map X Y
  | _, _, .host value => value
  | _, _, .subst body tuple => (tuple.execute model).thenMap (body.execute model)
  | _, _, .apply name tuple => ((model name).atTuple (tuple.execute model)).value

end Terms

namespace Sequents

def read : ∀ {X Y : Context.{u}}, Sequents p X Y → Terms p X Y
  | _, _, .host value => .host value
  | _, _, .cut body tuple => .subst body.read tuple.read
  | _, _, .head name => .apply name (.host (Map.identityMap (p.arguments name)))

def execute (model : (name : Name) → Head (p.result name)) : ∀ {X Y : Context.{u}}, Sequents p X Y → Map X Y
  | _, _, .host value => value
  | _, _, .cut body tuple => (tuple.execute model).thenMap (body.execute model)
  | _, _, .head name => (model name).value

end Sequents

theorem compile_executes {X Y : Context.{u}} (model : (name : Name) → TermRule (p.result name)) (term : Terms p X Y) :
    term.compile.execute (fun name => (model name).toHead) = term.execute model := by
  induction term with
  | host => rfl
  | subst _ _ body tuple => simp only [Terms.compile, Terms.execute, Sequents.execute, body, tuple]
  | apply name tuple ih =>
    simp only [Terms.compile, Terms.execute, Sequents.execute, ih]
    exact (model name).head_application (tuple.execute model)

theorem read_executes {X Y : Context.{u}} (model : (name : Name) → Head (p.result name)) (proof : Sequents p X Y) :
    proof.read.execute (fun name => (model name).toTermRule) = proof.execute model := by
  induction proof with
  | host => rfl
  | cut _ _ body tuple => simp only [Terms.execute, Sequents.read, Sequents.execute, body, tuple]
  | head => exact Map.equal_of_apply_eq fun _ => rfl

/-- Extra equations can be supplied in any checked generic context.
Their sequent instances are compiled using the same constructors as
terms, so branch expressions may contain other rules of the signature. -/
abbrev Laws (p : Presentation.{u,v} Name) := ∀ {X Y : Context.{u}}, Terms p X Y → Terms p X Y → Prop

inductive TermEq (laws : Laws p) : ∀ {X Y : Context.{u}}, Terms p X Y → Terms p X Y → Prop where
  | refl {X Y : Context.{u}} (term : Terms p X Y) : TermEq laws term term
  | symm {X Y : Context.{u}} {left right : Terms p X Y} : TermEq laws left right → TermEq laws right left
  | trans {X Y : Context.{u}} {left middle right : Terms p X Y} :
      TermEq laws left middle → TermEq laws middle right → TermEq laws left right
  | subst {X Y Z : Context.{u}} {body next : Terms p Y Z} {arg arg' : Terms p X Y} :
      TermEq laws body next → TermEq laws arg arg' → TermEq laws (.subst body arg) (.subst next arg')
  | apply {X : Context.{u}} (name : Name) {arg arg' : Terms p X (p.arguments name)} :
      TermEq laws arg arg' → TermEq laws (.apply name arg) (.apply name arg')
  | identity {X Y : Context.{u}} (term : Terms p X Y) : TermEq laws (.subst term (.host (Map.identityMap X))) term
  | identityBody {X Y : Context.{u}} (term : Terms p X Y) : TermEq laws (.subst (.host (Map.identityMap Y)) term) term
  | associate {W X Y Z : Context.{u}} (body : Terms p Y Z) (middle : Terms p X Y) (arg : Terms p W X) :
      TermEq laws (.subst (.subst body middle) arg) (.subst body (.subst middle arg))
  | hostSubst {X Y Z : Context.{u}} (body : Map Y Z) (arg : Map X Y) :
      TermEq laws (.subst (.host body) (.host arg)) (.host (arg.thenMap body))
  | exchange {X Y : Context.{u}} (name : Name) (tuple : Terms p Y (p.arguments name)) (arg : Terms p X Y) :
      TermEq laws (.subst (.apply name tuple) arg) (.apply name (.subst tuple arg))
  | law {X Y : Context.{u}} {left right : Terms p X Y} : laws left right → TermEq laws left right

inductive SequentEq (laws : Laws p) : ∀ {X Y : Context.{u}}, Sequents p X Y → Sequents p X Y → Prop where
  | refl {X Y : Context.{u}} (proof : Sequents p X Y) : SequentEq laws proof proof
  | symm {X Y : Context.{u}} {left right : Sequents p X Y} : SequentEq laws left right → SequentEq laws right left
  | trans {X Y : Context.{u}} {left middle right : Sequents p X Y} :
      SequentEq laws left middle → SequentEq laws middle right → SequentEq laws left right
  | cut {X Y Z : Context.{u}} {body next : Sequents p Y Z} {arg arg' : Sequents p X Y} :
      SequentEq laws body next → SequentEq laws arg arg' → SequentEq laws (.cut body arg) (.cut next arg')
  | identity {X Y : Context.{u}} (proof : Sequents p X Y) : SequentEq laws (.cut proof (.host (Map.identityMap X))) proof
  | identityBody {X Y : Context.{u}} (proof : Sequents p X Y) : SequentEq laws (.cut (.host (Map.identityMap Y)) proof) proof
  | associate {W X Y Z : Context.{u}} (body : Sequents p Y Z) (middle : Sequents p X Y) (arg : Sequents p W X) :
      SequentEq laws (.cut (.cut body middle) arg) (.cut body (.cut middle arg))
  | hostCut {X Y Z : Context.{u}} (body : Map Y Z) (arg : Map X Y) :
      SequentEq laws (.cut (.host body) (.host arg)) (.host (arg.thenMap body))
  | law {X Y : Context.{u}} {left right : Terms p X Y} : laws left right → SequentEq laws left.compile right.compile

variable {laws : Laws p} {X Y Z : Context.{u}}

theorem compile_preserves {left right : Terms p X Y} (same : TermEq laws left right) :
    SequentEq laws left.compile right.compile := by
  induction same with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ before after => exact .trans before after
  | subst _ _ body arg => exact .cut body arg
  | apply _ _ arg => exact .cut (.refl _) arg
  | identity _ => exact .identity _
  | identityBody _ => exact .identityBody _
  | associate _ _ _ => exact .associate _ _ _
  | hostSubst _ _ => exact .hostCut _ _
  | exchange _ _ _ => exact .associate _ _ _
  | law declared => exact .law declared

theorem term_round_trip (term : Terms p X Y) : TermEq laws term.compile.read term := by
  induction term with
  | host _ => exact .refl _
  | subst _ _ body arg => exact .subst body arg
  | apply name tuple ih =>
    exact .trans (.exchange name (.host (Map.identityMap (p.arguments name))) tuple.compile.read)
      (.apply name (.trans (.identityBody _) ih))

theorem sequent_round_trip (proof : Sequents p X Y) : SequentEq laws proof.read.compile proof := by
  induction proof with
  | host _ => exact .refl _
  | cut _ _ body arg => exact .cut body arg
  | head _ => exact .identity _

theorem read_preserves {left right : Sequents p X Y} (same : SequentEq laws left right) :
    TermEq laws left.read right.read := by
  induction same with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ before after => exact .trans before after
  | cut _ _ body arg => exact .subst body arg
  | identity _ => exact .identity _
  | identityBody _ => exact .identityBody _
  | associate _ _ _ => exact .associate _ _ _
  | hostCut _ _ => exact .hostSubst _ _
  | law declared =>
    exact .trans (term_round_trip _) (.trans (.law declared) (.symm (term_round_trip _)))

theorem compile_reflects {left right : Terms p X Y} :
    SequentEq laws left.compile right.compile ↔ TermEq laws left right :=
  ⟨fun equality =>
    .trans (.symm (term_round_trip left)) (.trans (read_preserves equality) (term_round_trip right)),
    compile_preserves⟩

/-- A model of the declared term equations and a model of their
compiled sequent equations impose the same conditions on the actual
maps, including equations with nested rule calls. -/
def TermModels (laws : Laws p) (model : (name : Name) → TermRule (p.result name)) : Prop :=
  ∀ {X Y : Context.{u}} {left right : Terms p X Y},
    laws left right → left.execute model = right.execute model

def SequentModels (laws : Laws p) (model : (name : Name) → Head (p.result name)) : Prop :=
  ∀ {X Y : Context.{u}} {left right : Terms p X Y},
    laws left right → left.compile.execute model = right.compile.execute model

theorem models_compile (model : (name : Name) → TermRule (p.result name)) :
    SequentModels laws (fun name => (model name).toHead) ↔ TermModels laws model := by
  constructor <;> intro valid X Y left right same
  · simpa only [compile_executes] using valid same
  · simpa only [compile_executes] using valid same

theorem models_read (model : (name : Name) → Head (p.result name)) :
    TermModels laws (fun name => (model name).toTermRule) ↔ SequentModels laws model := by
  have comparison := models_compile (laws := laws) (fun name => (model name).toTermRule)
  have roundTrip : (fun name => (model name).toTermRule.toHead) = model :=
    funext fun name => SignatureBindingRuleComparison.head_round_trip (model name)
  rw [roundTrip] at comparison
  exact comparison.symm

abbrev TermHom (laws : Laws p) (X Y : Context.{u}) := Quot (TermEq laws (X := X) (Y := Y))
abbrev SequentHom (laws : Laws p) (X Y : Context.{u}) := Quot (SequentEq laws (X := X) (Y := Y))

def compileHom (laws : Laws p) : TermHom laws X Y → SequentHom laws X Y :=
  Quot.lift (fun term => Quot.mk _ term.compile) (fun _ _ same => Quot.sound (compile_preserves same))

def readHom (laws : Laws p) : SequentHom laws X Y → TermHom laws X Y :=
  Quot.lift (fun proof => Quot.mk _ proof.read) (fun _ _ same => Quot.sound (read_preserves same))

theorem read_compile (term : TermHom laws X Y) : readHom laws (compileHom laws term) = term :=
  Quot.inductionOn term (fun term => Quot.sound (term_round_trip term))

theorem compile_read (proof : SequentHom laws X Y) : compileHom laws (readHom laws proof) = proof :=
  Quot.inductionOn proof (fun proof => Quot.sound (sequent_round_trip proof))

def TermHom.then (first : TermHom laws X Y) (next : TermHom laws Y Z) : TermHom laws X Z :=
  Quot.lift (fun arg =>
    Quot.lift (fun body => Quot.mk _ (.subst body arg))
      (fun _ _ same => Quot.sound (.subst same (.refl _))) next)
    (fun _ _ same =>
      Quot.inductionOn next (fun body => Quot.sound (.subst (.refl body) same))) first

def SequentHom.then (first : SequentHom laws X Y) (next : SequentHom laws Y Z) : SequentHom laws X Z :=
  Quot.lift (fun arg =>
    Quot.lift (fun body => Quot.mk _ (.cut body arg))
      (fun _ _ same => Quot.sound (.cut same (.refl _))) next)
    (fun _ _ same =>
      Quot.inductionOn next (fun body => Quot.sound (.cut (.refl body) same))) first

theorem compile_composition (first : TermHom laws X Y) (next : TermHom laws Y Z) :
    compileHom laws (first.then next) = (compileHom laws first).then (compileHom laws next) :=
  Quot.inductionOn first (fun _ => Quot.inductionOn next (fun _ => rfl))

theorem compile_identity (X : Context.{u}) :
    compileHom laws (Quot.mk _ (.host (Map.identityMap X))) =
      Quot.mk _ (.host (Map.identityMap X)) := rfl

def TermHom.identity (laws : Laws p) (X : Context.{u}) : TermHom laws X X :=
  Quot.mk _ (.host (Map.identityMap X))

def SequentHom.identity (laws : Laws p) (X : Context.{u}) : SequentHom laws X X :=
  Quot.mk _ (.host (Map.identityMap X))

theorem TermHom.leftUnit (arrow : TermHom laws X Y) : (TermHom.identity laws X).then arrow = arrow :=
  Quot.inductionOn arrow (fun term => Quot.sound (.identity term))

theorem TermHom.rightUnit (arrow : TermHom laws X Y) : arrow.then (TermHom.identity laws Y) = arrow :=
  Quot.inductionOn arrow (fun term => Quot.sound (.identityBody term))

theorem TermHom.associative {W : Context.{u}} (first : TermHom laws W X) (middle : TermHom laws X Y)
    (last : TermHom laws Y Z) : (first.then middle).then last = first.then (middle.then last) :=
  Quot.inductionOn first (fun arg => Quot.inductionOn middle (fun next => Quot.inductionOn last
    (fun body => Quot.sound (.symm (.associate body next arg)))))

theorem SequentHom.leftUnit (arrow : SequentHom laws X Y) : (SequentHom.identity laws X).then arrow = arrow :=
  Quot.inductionOn arrow (fun proof => Quot.sound (.identity proof))

theorem SequentHom.rightUnit (arrow : SequentHom laws X Y) : arrow.then (SequentHom.identity laws Y) = arrow :=
  Quot.inductionOn arrow (fun proof => Quot.sound (.identityBody proof))

theorem SequentHom.associative {W : Context.{u}} (first : SequentHom laws W X) (middle : SequentHom laws X Y)
    (last : SequentHom laws Y Z) : (first.then middle).then last = first.then (middle.then last) :=
  Quot.inductionOn first (fun arg => Quot.inductionOn middle (fun next => Quot.inductionOn last
    (fun body => Quot.sound (.symm (.associate body next arg)))))

end NatCubical.Glue.Sections.SignatureBindingSyntaxComparison
