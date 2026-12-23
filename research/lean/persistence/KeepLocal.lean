import KeepSeries

/-!
# Local weights certified on proper subrows
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def admissible (H : Graph V) (p q : V → ℝ) :=
  ∀ E ∈ H, ∀ v ∈ E, ∀ S ⊆ E.erase v, (∑ u ∈ S, q u) ≤ 1 - Transversal.rests p S

omit [DecidableEq V] in
theorem rests_le_one (hp : Valid p) (S : Finset V) : Transversal.rests p S ≤ 1 :=
  prod_le_one (fun i _ => sub_nonneg.mpr (hp i).2) (fun i _ => sub_le_self _ (hp i).1)

theorem free_scale (hp : Valid p) (H : Graph V) : admissible H p (fun _ => 0) := by
  intro E _ v _ S _
  simp [rests_le_one hp S]

theorem local_bound (hc : (core H Z).Nonempty) (h : admissible H p q) :
    Transversal.feasible (residual H Z) p q := by
  obtain ⟨v,hv⟩ := hc
  intro F hf S hs
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨he,ht⟩ := mem_filter.mp he
  refine h _ he _ ((mem_filter.mp hv).2.2 _ he ht) S fun u hu => mem_erase.mpr ?_
  obtain ⟨hu,hc⟩ := mem_sdiff.mp (hs hu)
  exact ⟨by rintro rfl;exact hc hv,hu⟩

theorem activity_bound (hr : ∀ E ∈ H, E.card ≤ k + 1) (hd : d ≤ 1) :
    admissible H (fun _ => d) (fun _ => Transversal.activity d k) := by
  intro E he v hv
  have hh : ∀ F ∈ ({E.erase v} : Graph V), F.card ≤ k := by
    intro F hf
    rw [mem_singleton.mp hf,card_erase_of_mem hv]
    have := hr E he
    omega
  exact Transversal.uniform hd hh _ (mem_singleton_self _)

theorem exact_one (hr : ∀ E ∈ H, E.card ≤ 2) (p : V → ℝ) :
    admissible H p p := by
  intro E he v hv S hs
  have h : S.card ≤ 1 := by
    have hl := card_le_card hs
    rw [card_erase_of_mem hv] at hl
    have := hr E he
    omega
  rcases Nat.eq_zero_or_pos S.card with h₀|h₀
  · simp [card_eq_zero.mp h₀,Transversal.rests]
  obtain ⟨u,rfl⟩ := card_eq_one.mp (le_antisymm h h₀)
  simp [Transversal.rests]

end
end Flagship.Containers.Routing.Persistence
