import CubicalSignatureMixedHistoryGuards
import CubicalSignatureAdaptiveSourceSemantics

namespace NatCubical.Glue.Sections.SignatureMixedGuardCompiler

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature checkSignature)
open SignatureKaposiKovacsConstructorTelescopeBridge (Constructor Field)
open SignatureKaposiKovacsLargeGuardedFields (BoundaryPolicy AcceptedLarge admitLarge LargeTerminal History)
open SignatureCompleteSignature (TypeHost)

universe u v m w

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (native : Host.{u}) {TermSyntax : Type w} (lexical : TypeHost.{u,w} TermSyntax) (translate : RawTerm → TermSyntax)

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq
set_option hygiene false in
local notation "Ordinary" => Constructor (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)

/-- An ordinary request comes from the selected declaration at its actual native and row prefixes. -/
structure OrdinaryCase (scope : Scope.{u}) (earlier : Stage) (written : RawType) where
  declaration : Ordinary
  source : declaration.type = written
  field : Field native lexical translate scope earlier declaration

structure Policy where
  boundaries : ∀ (scope : Scope.{u}) (_earlier : Stage) (written : RawType), BoundaryPolicy.{u,v} native scope written
  ordinary : ∀ (scope : Scope.{u}) (earlier : Stage) (written : RawType),
    Option (OrdinaryCase native lexical translate scope earlier written)

structure Accepted (scope : Scope.{u}) (earlier : Stage) (written : RawSignature) where
  finish : Scope.{u}
  terminal : Stage
  history : History.{u,v,m,w} native lexical translate scope earlier written finish terminal

variable {native lexical translate}

namespace Accepted

def pushLarge {scope : Scope.{u}} {earlier : Stage} {first : RawType} {rest : RawSignature}
    {boundaries : BoundaryPolicy.{u,v} native scope first} (field : AcceptedLarge native scope first boundaries)
    (tail : Accepted.{u,v,m,w} native lexical translate (scope.bind field.formed) earlier rest) :
    Accepted.{u,v,m,w} native lexical translate scope earlier (first :: rest) :=
  ⟨tail.finish, tail.terminal, .large field tail.history⟩

def pushOrdinary {scope : Scope.{u}} {earlier : Stage} {first : RawType} {rest : RawSignature}
    (entry : OrdinaryCase native lexical translate scope earlier first) (small : ¬ LargeTerminal first)
    (tail : Accepted.{u,v,m,w} native lexical translate entry.field.nextScope entry.field.nextStage rest) :
    Accepted.{u,v,m,w} native lexical translate scope earlier (first :: rest) :=
  entry.source ▸ (⟨tail.finish, tail.terminal, .ordinary (entry.source.symm ▸ small) entry.field tail.history⟩ :
    Accepted.{u,v,m,w} native lexical translate scope earlier (entry.declaration.type :: rest))

end Accepted

variable (policy : Policy.{u,v,m,w} native lexical translate)

/-- Run the original large guard selector or the accepted ordinary request reader, as determined
    by the written terminal type, then recurse at the returned native and row prefixes. -/
def compile : ∀ (written : RawSignature) (scope : Scope.{u}) (earlier : Stage),
    Option (Accepted.{u,v,m,w} native lexical translate scope earlier written)
  | [], scope, earlier => some ⟨scope, earlier, .empty scope earlier⟩
  | first :: rest, scope, earlier => by
    classical
    exact if large : LargeTerminal first then
      (admitLarge native scope first (policy.boundaries scope earlier first)).bind fun field =>
        (compile rest (scope.bind field.formed) earlier).map (Accepted.pushLarge field)
    else
      (policy.ordinary scope earlier first).bind fun entry =>
        (compile rest entry.field.nextScope entry.field.nextStage).map (Accepted.pushOrdinary entry large)

theorem compile_large_exact (scope : Scope.{u}) (earlier : Stage) (first : RawType) (rest : RawSignature)
    (large : LargeTerminal first) (result : Accepted.{u,v,m,w} native lexical translate scope earlier (first :: rest)) :
    compile policy (first :: rest) scope earlier = some result ↔
      ∃ field : AcceptedLarge native scope first (policy.boundaries scope earlier first),
        admitLarge native scope first (policy.boundaries scope earlier first) = some field ∧
        ∃ tail : Accepted.{u,v,m,w} native lexical translate (scope.bind field.formed) earlier rest,
          compile policy rest (scope.bind field.formed) earlier = some tail ∧ Accepted.pushLarge field tail = result := by
  classical
  rw [compile, dite_eq_left large, Option.bind_eq_some_iff]
  exact exists_congr fun field => and_congr_right fun _ => Option.map_eq_some_iff

theorem compile_ordinary_exact (scope : Scope.{u}) (earlier : Stage) (first : RawType) (rest : RawSignature)
    (small : ¬ LargeTerminal first) (result : Accepted.{u,v,m,w} native lexical translate scope earlier (first :: rest)) :
    compile policy (first :: rest) scope earlier = some result ↔
      ∃ entry : OrdinaryCase native lexical translate scope earlier first, policy.ordinary scope earlier first = some entry ∧
        ∃ tail : Accepted.{u,v,m,w} native lexical translate entry.field.nextScope entry.field.nextStage rest,
          compile policy rest entry.field.nextScope entry.field.nextStage = some tail ∧ Accepted.pushOrdinary entry small tail = result := by
  classical
  rw [compile, dite_eq_right small, Option.bind_eq_some_iff]
  exact exists_congr fun entry => and_congr_right fun _ => Option.map_eq_some_iff

variable (written : RawSignature) (scope : Scope.{u}) (earlier : Stage)
  (accepted : (compile policy written scope earlier).isSome)

set_option hygiene false in
local notation "Result" => (compile policy written scope earlier).get accepted
set_option hygiene false in
local notation "Chain" => (Result).history.ordinaryChain

/-- The accepted mixed compilation replays the original signature checker at its exact final scope. -/
theorem native_replays : checkSignature native scope written = some (Result).finish :=
  (Result).history.native_replays

/-- Over the admitted native field graphs, the ordinary projection of the accepted mixed chain
    has the original row-seed universal property. -/
theorem ordinary_initial {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (target : (Result).terminal.Rows Y) (full : (Result).terminal.Full target) (separated : RowImage.Separated target)
    (given : RowImage.Strict seed ((Chain).reduct target)) :
    ∃ extension : RowImage.Strict ((Chain).freeStrictRows seed) target,
      ((Chain).strictSeed seed).thenMap ((Chain).restrictStrict extension) = given ∧
      ∀ other : RowImage.Strict ((Chain).freeStrictRows seed) target,
        ((Chain).strictSeed seed).thenMap ((Chain).restrictStrict other) = given → other = extension :=
  (Chain).free_strict_initial seed target full separated given

end
end NatCubical.Glue.Sections.SignatureMixedGuardCompiler
