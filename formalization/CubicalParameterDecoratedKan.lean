import CubicalParameterDecoratedQuote
import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open BoundSides (CubeSub)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient endpointSite generic_endpoint)
open MixedSubstitution (TermField)
open ScheduledRussellProducts (Small)

namespace DependentKanValue

private theorem section_same {context : Presheaf.{0}} {type : Small context} {first next : Section type}
    (same : first.member = next.member) : first = next := by
  cases first
  cases next
  cases same
  rfl

variable {context : Presheaf.{0}} {ambient : Ambient context} {arity : Nat}
variable {faces : Fin arity → DependentKan.Exterior context}
variable {cap : Section (ambient.reindex (endpointSite context false))}
variable {sides : DependentKan.Sides faces ambient}

private def kernelField (valid : DependentKan.Valid faces cap sides) (kernel : KanKernel ambient) :
    TermField ambient (endpointSite context true) where
  member :=
    { apply := fun site => kernel.run (DependentKan.box valid site) (DependentKan.boxAllowed valid site)
      natural := fun site sub => by
        rw [kernel.exact, kernel.exact]
        exact (ambient.kan.natural (DependentKan.box valid site) _ sub).trans
          (ambient.kan.compose_equal (DependentKan.box_pull valid site sub) _ _) }
  indexed site := (kernel.atUpper (DependentKan.box valid site) _).trans (generic_endpoint context site true)

def byKernel (valid : DependentKan.Valid faces cap sides) (kernel : KanKernel ambient) :
    Section (ambient.reindex (endpointSite context true)) :=
  Section.recover (Comparison.canonical ambient (endpointSite context true)) (kernelField valid kernel)

theorem byKernel_exact (valid : DependentKan.Valid faces cap sides) (kernel : KanKernel ambient) :
    byKernel valid kernel = DependentKan.compose valid := by
  symm
  apply section_same
  apply Section.recover_unique (Comparison.canonical ambient (endpointSite context true))
  intro d site
  exact (DependentKan.compose_exact valid site).trans (kernel.exact _ _).symm

/-- A single wall has been certified active on the whole actual base. -/
structure FullWall {context : Presheaf.{0}} {arity : Nat} (faces : Fin arity → DependentKan.Exterior context) where
  index : Fin arity
  full : ∀ {d} (site : context.At d), (faces index).face.holds site

private def wallField (wall : FullWall faces) (sides : DependentKan.Sides faces ambient) :
    TermField ambient (endpointSite context true) where
  member :=
    { apply := fun site => ambient.family.total.restrict
        (DependentKan.sideLine (faces wall.index) (sides wall.index) ⟨site, wall.full site⟩) (CubeSub.close true)
      natural := fun site sub => by
        rw [ambient.family.total.compose, ← CubeSub.lift_close, ← ambient.family.total.compose]
        exact congrArg (fun value => ambient.family.total.restrict value (CubeSub.close true))
          (DependentKan.sideLine_restrict (faces wall.index) (sides wall.index) ⟨site, wall.full site⟩ sub) }
  indexed site :=
    ((ambient.family.projection.natural _ _).symm.trans
      (congrArg (fun value => (Russell.UATransport.intervalProduct context).restrict value (CubeSub.close true))
        (DependentKan.sideLine_parameter (faces wall.index) (sides wall.index) ⟨site, wall.full site⟩))).trans
        (generic_endpoint context site true)

def byWall (wall : FullWall faces) (sides : DependentKan.Sides faces ambient) :
    Section (ambient.reindex (endpointSite context true)) :=
  Section.recover (Comparison.canonical ambient (endpointSite context true)) (wallField wall sides)

theorem byWall_exact (valid : DependentKan.Valid faces cap sides) (wall : FullWall faces) :
    byWall wall sides = DependentKan.compose valid := by
  symm
  apply section_same
  apply Section.recover_unique (Comparison.canonical ambient (endpointSite context true))
  intro d site
  have upper := DependentKan.compose_on_row valid site (CubeSub.identity : CubeSub d d) wall.index
    (wall.full (context.restrict site CubeSub.identity))
  rw [ambient.family.total.identity] at upper
  have sameSite : (⟨context.restrict site CubeSub.identity, wall.full (context.restrict site CubeSub.identity)⟩ :
      (faces wall.index).face.context.At d) = ⟨site, wall.full site⟩ := Subtype.ext (context.identity site)
  rw [sameSite] at upper
  exact upper

def FullWall.pull {localContext : Presheaf.{0}} (wall : FullWall faces) (change : Map localContext context) :
    FullWall (fun i => (faces i).pull change) :=
  ⟨wall.index, fun site => wall.full (change.apply site)⟩

private def selectWallWith {context : Presheaf.{0}} {arity : Nat} (source : FiniteGenerators context)
    (faces : Fin arity → DependentKan.Exterior context) : List (Fin arity) → Option (FullWall faces)
  | [] => none
  | i :: rest =>
    if available : source.fullTest (faces i) = true then
      some ⟨i, (source.fullTest_exact (faces i)).mp available⟩
    else selectWallWith source faces rest

def selectWall {context : Presheaf.{0}} {arity : Nat} (source : FiniteGenerators context)
    (faces : Fin arity → DependentKan.Exterior context) : Option (FullWall faces) :=
  selectWallWith source faces (List.finRange arity)

private theorem selectWallWith_exhausted {context : Presheaf.{0}} {arity : Nat} (source : FiniteGenerators context)
    (faces : Fin arity → DependentKan.Exterior context) {rows : List (Fin arity)}
    (failed : selectWallWith source faces rows = none) (wall : FullWall faces) (listed : wall.index ∈ rows) :
    False := by
  induction rows with
  | nil => simp at listed
  | cons i rest ih =>
    simp only [selectWallWith] at failed
    split at failed
    · contradiction
    · rename_i rejected
      rcases List.mem_cons.mp listed with h | amongTail
      · exact rejected ((source.fullTest_exact (faces i)).mpr (h ▸ wall.full))
      · exact ih failed amongTail

theorem selectWall_exhausted {context : Presheaf.{0}} {arity : Nat} (source : FiniteGenerators context)
    (faces : Fin arity → DependentKan.Exterior context) (failed : selectWall source faces = none) :
    ¬ Nonempty (FullWall faces) := by
  rintro ⟨wall⟩
  exact selectWallWith_exhausted source faces failed wall (List.mem_finRange wall.index)

end DependentKanValue

open DependentKanValue (FullWall)

/-- A search policy can support additional contexts by supplying
checked witnesses for full walls. A positive result always covers
every generalized site in its actual input context. -/
structure KanWallSearch where
  select : ∀ {context : Presheaf.{0}} {arity : Nat} (faces : Fin arity → DependentKan.Exterior context),
    Option (FullWall faces)

def KanWallSearch.empty : KanWallSearch := ⟨fun _ => none⟩

inductive KanContraction {context : Presheaf.{0}} {ambient : Ambient context} {arity : Nat}
    (faces : Fin arity → DependentKan.Exterior context) where
  | kernel (kernel : KanKernel ambient)
  | wall (found : FullWall faces)

def selectKanContraction {context : Presheaf.{0}} {ambient : Ambient context} {arity : Nat}
    (search : KanWallSearch) (faces : Fin arity → DependentKan.Exterior context) (formed : Derivation _ ambient) :
    Option (KanContraction (ambient := ambient) faces) :=
  match selectKanKernel formed with
  | some kernel => some (.kernel kernel)
  | none => (search.select faces).map .wall

/-- Re-index a computed leaf using the exact comparison with the
original section. Its value is what the selected algorithm computed. -/
def suppliedExact {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (form : Derivation context type) {member : Section type} (computed : Section type) (same : computed = member) :
    ParameterDecorated scope member :=
  same ▸ .given form computed

theorem suppliedExact_eq {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (form : Derivation context type) {member : Section type} (computed : Section type) (same : computed = member) :
    suppliedExact (scope := scope) form computed same = .given form member := by
  cases same
  rfl

def KanContraction.contract {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    {arity : Nat} {faces : Fin arity → DependentKan.Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : DependentKan.Sides faces ambient}
    (root : KanContraction (ambient := ambient) faces) (formed : Derivation _ ambient)
    (valid : DependentKan.Valid faces cap sides) :
    ParameterDecorated scope (DependentKan.compose valid) :=
  match root with
  | .kernel selected => suppliedExact (.pull formed (endpointSite context true)) (DependentKanValue.byKernel valid selected)
      (DependentKanValue.byKernel_exact valid selected)
  | .wall selected => suppliedExact (.pull formed (endpointSite context true)) (DependentKanValue.byWall selected sides)
      (DependentKanValue.byWall_exact valid selected)

theorem KanContraction.contract_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : Ambient context} {arity : Nat} {faces : Fin arity → DependentKan.Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : DependentKan.Sides faces ambient}
    (root : KanContraction (ambient := ambient) faces) (formed : Derivation _ ambient)
    (valid : DependentKan.Valid faces cap sides) :
    root.contract (scope := scope) formed valid = .given (.pull formed (endpointSite context true)) (DependentKan.compose valid) := by
  cases root <;> exact suppliedExact_eq _ _ _

theorem KanContraction.contract_overlap {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : Ambient context} {arity : Nat} {faces : Fin arity → DependentKan.Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : DependentKan.Sides faces ambient}
    (first next : KanContraction (ambient := ambient) faces) (formed : Derivation _ ambient)
    (valid : DependentKan.Valid faces cap sides) :
    first.contract (scope := scope) formed valid = next.contract formed valid :=
  (first.contract_eq formed valid).trans (next.contract_eq formed valid).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated
