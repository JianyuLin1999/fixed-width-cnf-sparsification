import HubLift

/-!
# Disjoint copies remove the additive cost without changing any constant
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

theorem general (ht : Sparse.{u} r l q a c) (ha : 0 ≤ a) (hq : 0 < q) (hc : 0 ≤ c)
    (hr : 2 ≤ r) : General.{u} r q a c := by
  intro U _ A D hb y hh
  rcases le_or_gt y 0 with hy|hy
  · exact (mul_nonpos_of_nonneg_of_nonpos hc hy).trans (nonneg_loss ha hb.base)
  obtain ⟨E,hE⟩ := hh.has hy
  obtain ⟨v,_⟩ := (hb E hE).1
  by_contra! he
  have hp := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt (a / (c*y - loss (odds a) A D))
  have hn' : 0 < n := by
    exact_mod_cast (div_nonneg ha hp.le).trans_lt hn
  let K := (univ : Finset (Fin n))
  have h := pay_rank ht ha hq hr (many_rank hb K) (many_heavy hb K hq.le hh)
    (v,⟨0,hn'⟩)
  rw [many_loss hb K (odds_nonneg ha),show K.card = n by simp [K]] at h
  linarith only [(div_lt_iff₀ hp).mp hn,h]

theorem equivalent (hr : 2 ≤ r) (hq : 0 < q) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    General.{u} r q a c ↔ Sparse.{u} r l q a c := by
  exact ⟨fun h U _ A D hA => h U A D hA.rank, fun h => general h ha hq hc hr⟩

end
end Flagship.Containers.Routing.Hub
