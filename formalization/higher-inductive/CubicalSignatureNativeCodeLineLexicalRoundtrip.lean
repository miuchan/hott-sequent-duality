import CubicalSignatureNativeCodeLineGeometry
import CubicalSignatureKaposiKovacsLargeGuardedFields

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineLexicalRoundtrip

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsLargeGuardedFields
  (Graph MatchingLine codeIdentityLine codeIdentityLine_graph codeIdentityGraph_line)
open SignatureNativeCodeLineGeometry (Realized changeIdentity read_nameLine nameLine_substitute)
open SignatureNativeCodeLinePullbacks (readLine lineFamily lineFamily_endpoint)

universe u

noncomputable section

variable {A X Y : Context.{u}} {first last : Term A russellUniverse.{u}} {site : Map X A}

private abbrev EndpointType (first last : Term A russellUniverse.{u}) (site : Map X A) :=
  changeIdentity ⟨first.name, last.name⟩ site

def ofLine (line : MatchingLine first last site) : Realized (EndpointType first last site) where
  family := lineFamily line.line
  atEnd side := by
    refine (lineFamily_endpoint line.line side).trans (congrArg Russell.decodeFibrant ?_)
    cases side
    · exact line.lower
    · exact line.upper

def toLine (model : Realized (EndpointType first last site)) : MatchingLine first last site :=
  ⟨model.line, model.line_signed false, model.line_signed true⟩

theorem ofLine_toLine (model : Realized (EndpointType first last site)) : ofLine (toLine model) = model :=
  Realized.ext model.line_family

theorem toLine_ofLine (selected : MatchingLine first last site) : toLine (ofLine selected) = selected :=
  MatchingLine.ext ((congrArg readLine (Russell.classify_decodeFibrant _)).trans (read_nameLine selected.line))

/-- The source graph names the actual small display over the whole clock. -/
def ofGraph (graph : Graph (.codeIdentity first last) site) : Realized (EndpointType first last site) :=
  ofLine (codeIdentityLine first last graph)

/-- Reconstruct the graph in the original checked formation and parameter
    scope, by reading the displayed line with its two exact endpoint names. -/
def toGraph (model : Realized (EndpointType first last site)) : Graph (.codeIdentity first last) site :=
  (toLine model).graph

theorem toGraph_ofGraph (graph : Graph (.codeIdentity first last) site) : toGraph (ofGraph graph) = graph :=
  (congrArg MatchingLine.graph (toLine_ofLine (codeIdentityLine first last graph))).trans
    (codeIdentityGraph_line first last graph)

theorem ofGraph_toGraph (model : Realized (EndpointType first last site)) : ofGraph (toGraph model) = model :=
  (congrArg ofLine (codeIdentityLine_graph first last (toLine model))).trans (ofLine_toLine model)

theorem ofGraph_reads (graph : Graph (.codeIdentity first last) site) :
    (ofGraph graph).line = (codeIdentityLine first last graph).line :=
  congrArg MatchingLine.line (toLine_ofLine (codeIdentityLine first last graph))

private theorem namedLine_pull (graph : Graph (.codeIdentity first last) site) (change : Map Y X) :
    codeIdentityLine first last (graph.pull change) = (codeIdentityLine first last graph).pull first last change := by
  let matched := codeIdentityLine first last graph
  have names : (matched.pull first last change).graph = graph.pull change :=
    (MatchingLine.graph_pull first last matched change).trans
      (congrArg (fun value => value.pull change) (codeIdentityGraph_line first last graph))
  exact (congrArg (codeIdentityLine first last) names).symm.trans
    (codeIdentityLine_graph first last (matched.pull first last change))

/-- Pulling the original lexical graph reindexes its chosen small family
    on the actual cylinder, including the selected Kan operation. -/
theorem ofGraph_pull (graph : Graph (.codeIdentity first last) site) (change : Map Y X) :
    ofGraph (graph.pull change) = (ofGraph graph).reindex change :=
  Realized.ext
    ((congrArg (fun line : MatchingLine first last (change.thenMap site) => lineFamily line.line) (namedLine_pull graph change)).trans
      ((congrArg Russell.decodeFibrant (nameLine_substitute (codeIdentityLine first last graph).line change)).trans
        (Russell.decodeFibrant_reindex _ _).symm))

theorem toGraph_reindex (model : Realized (EndpointType first last site)) (change : Map Y X) :
    toGraph (model.reindex change) = (toGraph model).pull change :=
  (congrArg toGraph
    ((congrArg (fun original => original.reindex change) (ofGraph_toGraph model)).symm.trans
      (ofGraph_pull (toGraph model) change).symm)).trans
    (toGraph_ofGraph ((toGraph model).pull change))

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineLexicalRoundtrip
