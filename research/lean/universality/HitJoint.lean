import HitBridge

/-!
# Simultaneous coverage and universality
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

def joint (Δ : ℕ) (G : Host n) := mark (¬AllDegree G Δ ∨ ¬isolatedCount Δ G ≤ 0)
def jointFail (n Δ : ℕ) (p : ℝ) := coin (pairs n) p (joint Δ)

theorem hit_more (h : G ⊆ H) (Δ : ℕ) : unhit Δ H ⊆ unhit Δ G := by
  apply sdiff_subset_sdiff (Subset.refl _)
  apply biUnion_subset_biUnion_of_subset_left id
  intro E he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h₁,h₂.trans h⟩

theorem joint_anti (n Δ : ℕ) : Antitone (joint (n:=n) Δ) := by
  intro G H h
  apply mark_order
  rintro (hh|hh)
  · exact Or.inl (fun hg => hh (fun J hj hd => by
      obtain ⟨σ,hσ⟩ := hg J hj hd
      exact ⟨σ,hσ.trans h⟩))
  exact Or.inr (fun hg => hh ((card_le_card (hit_more h Δ)).trans hg))

theorem covered (hn : 2*(Δ+1) ≤ n) (hg : abundant G (Δ+1) (n%(Δ+1))) :
    isolatedCount Δ G ≤ 0 := by
  by_contra! h
  obtain ⟨v,hv⟩ := card_pos.mp h
  obtain ⟨N,hN,hd⟩ := abundant_avoid (T:={v}) hg (Nat.mod_le ..)
    (by rw [card_singleton]; have := Nat.mod_lt n (show 0 < Δ+1 by omega); omega)
  exact disjoint_left.mp hd (forced_in (G:=G) ⟨N,hN,rfl⟩ hv) (mem_singleton_self _)

theorem joint_bound (hn : 2*(Δ+1) ≤ n)
    (hp : Plan n (Δ+1) Δ D b (rho (Δ+1)) α η a)
    (hq : 0 ≤ q) (hs : q + rate n (α+η) ≤ p) (hu : p ≤ 1) :
    jointFail n Δ p ≤ stockFailure n (Δ+1) b a q + slack n := by
  have hn' : 0 < n := by omega
  let r := rate n (α+η)
  have hr : 0 < r := rate_pos hn' _
  have ht := hp.prob
  have hq' : q ≤ 1 := le_trans (le_add_of_nonneg_right hr.le) (hs.trans hu)
  have hl : q+r-q*r ≤ p := (sub_le_self _ (mul_nonneg hq hr.le)).trans hs
  have hx : 0 ≤ q+r-q*r := by linarith [mul_le_mul_of_nonneg_right hq' hr.le]
  refine (coin_decreasing hx hl hu (joint_anti ..) (pairs n)).trans ?_
  rw [←coin_union]
  unfold stockFailure
  conv_rhs => rhs;rw [←coin_fixed (pairs n) q (slack n)]
  rw [←coin_plus]
  refine coin_mono hq hq' fun G _ => ?_
  by_cases h : stocked G (Δ+1) b a
  · rw [mark,if_neg (not_not.mpr h),zero_add]
    refine le_trans ?_ (conditional_failure hn' hp h)
    refine coin_mono hr.le ht fun A _ => ?_
    have hcov := covered hn (stocked_mono (subset_union_left (s₂:=A)) h _ (grid_base hp.base b))
    exact mark_order (fun hh => hh.resolve_right (not_not.mpr hcov))
  rw [mark,if_pos h]
  refine le_trans (b:=coin (pairs n) r (fun _ => 1))
    (coin_mono hr.le ht fun _ _ => mark_upper _) ?_
  rw [coin_fixed]
  exact le_add_of_nonneg_right (slack_pos _).le

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
