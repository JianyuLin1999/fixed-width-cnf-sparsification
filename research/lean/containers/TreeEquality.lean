import TreeTransversals

/-!
# The exact cover price and law of a balanced transversal family
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

variable [Fintype V]

theorem transversal_rank (W : Finset V) (hw : W.Nonempty) (m : ℕ) :
    ranked (blow {W} m) (W ×ˢ univ) W.card := by
  intro Z hz
  refine within hz ?_
  intro E he
  rw [mem_singleton.mp he]
  exact ⟨hw,Subset.rfl,le_rfl⟩

theorem transversal_heavy (hm : 0 < m) (W : Finset V) :
    Heavy (1/m) 1 (blow {W} m) := by
  intro J hj
  obtain ⟨G,hg,hp⟩ := project_price hm (by norm_num : (0:ℝ) ≤ 1) hj
  obtain ⟨F,hf,-⟩ := hg.1 W (mem_singleton_self _)
  have hh : 1 ≤ G.card := card_pos.mpr ⟨F,hf⟩
  refine (le_trans ?_ hp)
  change 1 ≤ bill 1 G
  simpa [bill_sum] using (show (1:ℝ) ≤ G.card by exact_mod_cast hh)

theorem transversal_price (hm : 0 < m) (hw : W.Nonempty) :
    ∃ G, Covers G (blow {W} m) ∧ bill (1/m) G = 1 := by
  obtain ⟨v,hv⟩ := hw
  let f := fun i : Fin m => ({(v,i)} : Finset (V × Fin m))
  have hf : Injective f := by
    intro i j he
    simpa [f] using he
  refine ⟨univ.image f,⟨?_,?_⟩,?_⟩
  · intro E he
    obtain ⟨D,hd,he⟩ := mem_biUnion.mp he
    rw [mem_singleton.mp hd] at he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact ⟨_,mem_image_of_mem f (mem_univ (z v)),singleton_subset_iff.mpr
      (mem_image_of_mem (fun v => (v,z v)) hv)⟩
  · intro F hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    let z := fun _ : V => i
    refine ⟨singleton_nonempty _,copy W z,
      mem_biUnion.mpr ⟨W,mem_singleton_self _,mem_image_of_mem _ (mem_univ z)⟩,?_⟩
    exact singleton_subset_iff.mpr (mem_image_of_mem (fun v => (v,z v)) hv)
  rw [bill_sum,sum_image hf.injOn]
  simp [f,hm.ne']

theorem transversal_loss (hm : 0 < m) (hw : W.Nonempty) (ht : 0 ≤ t) :
    loss (odds (t/m)) (blow {W} m) (W ×ˢ univ) = rateCurve W.card t := by
  have h₁ : ∀ E ∈ ({W} : Graph V), E.Nonempty := by simpa using hw
  have he := (log_okay h₁ ht W).2
  have hh := sure_edge (Subset.rfl (s:=W)) t
  rw [hit] at hh
  rw [show law W t (okay {W}) = 1-chance t ^ W.card by linarith] at he
  rw [odds,preserve hm]
  change loss (odds t) {W} W = _
  unfold rateCurve
  linarith



end
end Flagship.Containers.Routing
