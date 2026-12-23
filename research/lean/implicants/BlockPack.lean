import BlockExtend

/-!
# Tensorization over arbitrary disjoint supports
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

variable {ι : Type*} {I : Finset ι} {L : ι → Screen V k}

def separateSites (L : ι → Screen V k) (I : Finset ι) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (L i).support (L j).support

theorem assemble (hk : 0 < k) (hd : separateSites L I) :
    ∃ B : Factor V k, B.sites = I.biUnion (fun i => (L i).support) ∧
      B.mult = ∏ i ∈ I, gain k (L i).loss ∧
      ∀ R, (∀ i ∈ I, (L i).accepts R) → B.accept R := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨base V k,by simp [base],by simp [base],fun _ _ => trivial⟩
  | @insert i I hi ih =>
    have hh : separateSites L I := fun j hj l hl =>
      hd j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
    obtain ⟨B,hs,hm,hw⟩ := ih hh
    have hD : Disjoint (L i).support B.sites := by
      rw [hs]
      apply disjoint_left.mpr
      intro v hv ht
      obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp ht
      exact disjoint_left.mp (hd i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (by rintro rfl;exact hi hj)) hv hv'
    refine ⟨B.attach hk (L i) hD,?_,?_,fun R hr =>
      ⟨hr i (mem_insert_self ..),hw R fun j hj => hr j (mem_insert_of_mem hj)⟩⟩
    · rw [biUnion_insert]
      exact congrArg ((L i).support ∪ ·) hs
    rw [prod_insert hi]
    exact congrArg (gain k (L i).loss * ·) hm

theorem packed (hk : 0 < k) (hd : separateSites L I) (hw : ∀ i ∈ I, (L i).support ⊆ W)
    (hr : ∀ E ∈ H, E.card ≤ k) (ha : ready H W A) (hb : ∀ R, 0 ≤ b R)
    (hg : majorizes A W b f) (ht : ∀ R ∈ A, ∀ i ∈ I, (L i).accepts R) :
    (∏ i ∈ I, gain k (L i).loss) * mass A (fun _ => scalar k) b ≤
      mean W (fun _ => 1/2) f := by
  obtain ⟨B,hs,hm,h⟩ := assemble hk hd
  rw [←hm]
  have hu : B.sites ⊆ W := by
    rw [hs]
    intro v hv
    obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hv
    exact hw i hi hv'
  exact B.bound hu hr ha hb hg fun R hR => h R (ht _ hR)

end Stability

end
end Flagship.Containers.Routing.Transversal
