import CubicalParameterDecoratedNormalization
import CubicalRawOrdinaryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- A replacement preserves the exact indexed section and its literal
formation. Its derivation can retain new and old local certificates. -/
structure Replacement {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (source : ParameterDecorated scope member) where
  term : ParameterDecorated scope member
  formation : term.read.formation = source.read.formation

theorem Replacement.reading {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} {source : ParameterDecorated scope member}
    (move : Replacement source) : move.term.inferredMember = source.inferredMember :=
  congrArg (InferredMember.mk type member) move.formation

def Replacement.refl {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (source : ParameterDecorated scope member) :
    Replacement source :=
  ⟨source, rfl⟩

def Replacement.thenMove {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} {source : ParameterDecorated scope member}
    (first : Replacement source) (later : Replacement first.term) : Replacement source :=
  ⟨later.term, later.formation.trans first.formation⟩

private def castReading {context : Presheaf.{0}} {scope : Telescope context count}
    {old next : InferredMember context} (term : ParameterDecorated scope old.member) (same : old = next) :
    ParameterDecorated scope next.member :=
  same ▸ term

private theorem castReading_formation {context : Presheaf.{0}} {scope : Telescope context count}
    {old next : InferredMember context} (term : ParameterDecorated scope old.member) (same : old = next)
    (formed : term.read.formation = old.formation) :
    (castReading term same).read.formation = next.formation := by
  subst next
  exact formed

def Replacement.ofReading {context : Presheaf.{0}} {scope : Telescope context count}
    {type actual : Small context} {member : Section type} {value : Section actual}
    (source : ParameterDecorated scope member) (next : ParameterDecorated scope value)
    (same : next.inferredMember = source.inferredMember) : Replacement source :=
  ⟨castReading next same, castReading_formation next same rfl⟩

/-- Equip a term with the specified formation using the local
identity certificate at its actual type. -/
def atFormation {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (form : Derivation context type)
    (term : ParameterDecorated scope member) : ParameterDecorated scope member :=
  .convert form (FibrantIso.identity type) term

section Ordinary

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {codomain : Small domain.family.total}

def betaBody {body : Section codomain} {argument : Section domain}
    (tail : Derivation _ codomain) (term : ParameterDecorated (.term scope domain) body) :
    ParameterDecorated scope (body.pull argument.member) :=
  atFormation (.pull tail argument.member) (term.pull scope argument.member)

theorem betaBody_exact {body : Section codomain} {argument : Section domain}
    (head : Derivation context domain) (tail : Derivation _ codomain)
    (term : ParameterDecorated (.term scope domain) body) (arg : ParameterDecorated scope argument) :
    (betaBody (argument := argument) tail term).inferredMember =
      (ParameterDecorated.apply tail (.lambda head term) arg).inferredMember :=
  congrArg (fun result => InferredMember.mk _ result (.pull tail argument.member))
    (section_eq_of_member (pi_beta body argument)).symm

def firstField {first : Section domain} (head : Derivation context domain)
    (left : ParameterDecorated scope first) : ParameterDecorated scope first :=
  atFormation head left

theorem firstField_exact {first : Section domain} {second : Section (codomain.reindex first.member)}
    (head : Derivation context domain) (tail : Derivation _ codomain)
    (left : ParameterDecorated scope first) (right : ParameterDecorated scope second) :
    (firstField head left).inferredMember = (ParameterDecorated.first head (.pair tail left right)).inferredMember :=
  congrArg (fun result => InferredMember.mk _ result head) (section_eq_of_member (sigma_beta_first first second)).symm

def secondField {first : Section domain} {second : Section (codomain.reindex first.member)}
    (tail : Derivation _ codomain) (right : ParameterDecorated scope second) :
    ParameterDecorated scope second :=
  atFormation (.pull tail first.member) right

theorem secondField_exact {first : Section domain} {second : Section (codomain.reindex first.member)}
    (tail : Derivation _ codomain) (left : ParameterDecorated scope first) (right : ParameterDecorated scope second) :
    (secondField tail right).inferredMember = (ParameterDecorated.second tail (.pair tail left right)).inferredMember :=
  (Typed.sigma_beta_second_observation (scope := scope) tail first second).symm

end Ordinary

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated
