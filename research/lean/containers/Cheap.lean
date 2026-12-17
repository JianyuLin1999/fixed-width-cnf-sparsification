import ExactContainers
import Codegree

namespace Flagship.Containers
open Finset
theorem cheap (V : Type*) [Fintype V] [DecidableEq V] : CheapInput V := by
  intro H r q β hr hq hq' hb hb' hw
  obtain ⟨R,K,part,leaves⟩ := exact_containers H hr hq (by linarith) hb hb' hw
  refine ⟨R,?_⟩
  intro I hi
  obtain ⟨S,hs,hcell⟩ := (part I).1.mp hi
  have hc := leaves S hs
  exact ⟨S,hcell.1,hcell.2.1,hc.sharp hq',hc.covers,
    fun F hf => (hc.edges F hf).1,hc.weight⟩

theorem sharp (V : Type*) [Fintype V] [DecidableEq V] : SharpInput V := by
  intro H r q β hr hq hq' hb hb' hw
  obtain ⟨R,K,part,leaves⟩ := exact_containers H hr hq (by linarith) hb hb' hw
  refine ⟨R,?_⟩
  intro I hi
  obtain ⟨S,hs,hcell⟩ := (part I).1.mp hi
  have hc := leaves S hs
  exact ⟨S,hcell.1,hcell.2.1,hc.tight hq',hc.covers,
    fun F hf => (hc.edges F hf).1,hc.weight⟩

end Flagship.Containers
