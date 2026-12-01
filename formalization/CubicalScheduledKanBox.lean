import CubicalPresheafKan
import ReadyCutRooted

namespace NatCubical.Glue.Sections.ScheduledKanBox

open BoundSides (CubeSub)

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
  {cof : Cofibrations} {d : Nat} {result : Type u}

abbrev UpperMember (box : Box over d) :=
  {value : family.At d // over.apply value = box.upper}

/-- Both graph inputs are actual checked fields of the same box. -/
structure Fields (box : Box over d) where
  cap : ReadyCuts.Rooted {value : family.At d // value = box.cap}
  side : ReadyCuts.Rooted {wall : Wall family box.extent // wall = box.side}

def Fields.ofBox (box : Box over d) : Fields box :=
  ⟨.atom ⟨box.cap, rfl⟩, .atom ⟨box.side, rfl⟩⟩

def Fields.project {family target : Presheaf.{u}} {context : Presheaf.{v}}
    {over : Map family context} {targetOver : Map target context}
    {box : Box over d} (fields : Fields box) (change : Map family target)
    (commutes : ∀ {d} (value : family.At d), targetOver.apply (change.apply value) = over.apply value) :
    Fields (box.map change commutes) :=
  ⟨fields.cap.map (fun read => ⟨change.apply read.val, congrArg change.apply read.property⟩),
    fields.side.map (fun read => ⟨read.val.map change, congrArg (fun walls => walls.map change) read.property⟩)⟩

private def install (box : Box over d)
    (cap : {value : family.At d // value = box.cap})
    (side : {wall : Wall family box.extent // wall = box.side}) : Box over d where
  parameter := box.parameter
  extent := box.extent
  cap := cap.val
  side := side.val
  capAt := cap.property.symm ▸ box.capAt
  sideAt := side.property.symm ▸ box.sideAt
  lower := by rw [cap.property, side.property]; exact box.lower

def chosen (kan : Kan cof over) (box : Box over d) (allowed : cof.allows box.extent) : UpperMember box :=
  ⟨kan.compose box allowed, kan.atUpper box allowed⟩

def compile {box : Box over d} (fields : Fields box)
    (kan : Kan cof over) (allowed : cof.allows box.extent) : ReadyCuts.Rooted (UpperMember box) :=
  fields.cap.map₂ fields.side fun cap side => ⟨kan.compose (install box cap side) allowed,
    kan.atUpper (install box cap side) allowed⟩

theorem compile_canonical {box : Box over d} (fields : Fields box)
    (kan : Kan cof over) (allowed : cof.allows box.extent) :
    (compile fields kan allowed).canonical = chosen kan box allowed := by
  unfold compile
  erw [ReadyCuts.Rooted.canonical_map₂]
  rcases fields.cap.canonical with ⟨_, rfl⟩
  rcases fields.side.canonical with ⟨_, rfl⟩
  rfl

def cut {box : Box over d} (fields : Fields box) (kan : Kan cof over) (allowed : cof.allows box.extent)
    (body : ReadyCuts.Rooted (UpperMember box → result)) : ReadyCuts.Rooted result :=
  (compile fields kan allowed).map₂ body (fun value continuation => continuation value)

theorem cut_canonical {box : Box over d} (fields : Fields box) (kan : Kan cof over) (allowed : cof.allows box.extent)
    (body : ReadyCuts.Rooted (UpperMember box → result)) :
    (cut fields kan allowed body).canonical = body.canonical (chosen kan box allowed) := by
  simp only [cut, ReadyCuts.Rooted.canonical_map₂, compile_canonical]

theorem cut_terminal {box : Box over d} (fields : Fields box) (kan : Kan cof over) (allowed : cof.allows box.extent)
    (body : ReadyCuts.Rooted (UpperMember box → result))
    {state : ReadyCuts.State (cut fields kan allowed body).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (cut fields kan allowed body).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := cut fields kan allowed body
    (state.values graph.root).map (cast graph.resultType) = some (body.canonical (chosen kan box allowed)) :=
  ((cut fields kan allowed body).terminal_value reached terminal).trans (congrArg some (cut_canonical fields kan allowed body))

def restrictMember {box : Box over d} (member : UpperMember box) (sub : CubeSub d e) :
    UpperMember (box.pull sub) :=
  ⟨family.restrict member.val sub,
    (over.natural member.val sub).symm.trans
      ((congrArg (fun value => context.restrict value sub) member.property).trans (Box.end_restrict box.parameter sub true))⟩

theorem chosen_restrict (kan : Kan cof over) (box : Box over d)
    (allowed : cof.allows box.extent) (sub : CubeSub d e) :
    restrictMember (chosen kan box allowed) sub = chosen kan (box.pull sub) (cof.pull allowed sub) :=
  Subtype.ext (kan.natural box allowed sub)

end NatCubical.Glue.Sections.ScheduledKanBox
