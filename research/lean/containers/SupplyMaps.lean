import StaticSupply

/-!
# From robust families to simultaneous fingerprints and covers
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

theorem nonneg_loss (ha : 0 ≤ a) (hb : Based H W) : 0 ≤ loss (odds a) H W := by
  obtain ⟨hp,he⟩ := log_okay (fun E hh => (hb E hh).1) ha W
  have hu : law W a (okay H) ≤ law W a (fun _ => 1) := by
    exact law_mono ha fun X _ => by unfold okay; split <;> norm_num
  rw [law_const] at hu
  have hlog := Real.log_nonpos hp.le hu
  linarith

theorem consequence (hd : 0 < d) (hb : 0 < b) (hq : 0 < q)
    (h : ∀ m : ℕ, 0 < m → Supply (V × Fin m) r k q d b x) :
    Intensity V r q (rate d k) (4096*d*b) := by
  intro W A ha
  have hr : ranked A W r := ha
  obtain ⟨G,hg,hm⟩ := optimum hr.base q
  refine ⟨G,hg,?_⟩
  rcases eq_or_lt_of_le (bill_pos hq.le G) with hy|hy
  · change rate d k * bill q G ≤ _
    rw [←hy,mul_zero]
    exact mul_nonneg (by positivity) (nonneg_loss
      (by unfold rate; positivity) hr.base)
  · exact funded hd hb hq h hr hy hm

/-- The new graph may have arbitrarily many clones, and may then be replicated.
No bound on either multiplicity enters the constants. -/
theorem supplied [Fintype V] (hk : 0 < k) (hd : 0 < d) (hb : 0 < b)
    (he : 0 < e) (hq : 0 < q) (hδ : 0 < δ) (hs : δ ≤ 4096*d*b)
    (h : ∀ n : ℕ, 0 < n → q/n < e → ∀ m : ℕ, 0 < m →
      Supply ((V × Fin n) × Fin m) r k (q/n) d b x)
    (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Maps H W q δ (2*(4096*d*b)*rate d k) := by
  have h₀ : 0 < rate d k := by unfold rate; positivity
  apply from_intensity h₀ hs hq hδ _ hr W
  apply remove_cutoff he hq h₀.le
  intro n hn hl
  exact consequence hd hb (by positivity) (h n hn hl)

theorem base_certificate (hr : ranked H W r) (hk : r < 2^k) (ht : Heavy q (1/2) H) :
    Certificate q H W 1 k := by
  refine ⟨H,fun E he => ⟨(hr E he).2.1,?_⟩,?_,by simpa using ht⟩
  · rw [one_mul]
    exact lt_of_le_of_lt (hr E he).2.2 hk
  · exact fun I hi E he => card_pos.mpr (sdiff_nonempty.mpr (hi _ he))

end
end Flagship.Containers.Routing
