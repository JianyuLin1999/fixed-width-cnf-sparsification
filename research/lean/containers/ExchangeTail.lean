import TransferConstant

/-!
# Exponential avoidance for systems of low participation
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

theorem local_comparison [Fintype V] (h : LocalSystem H W D L Q b₀)
    (hr : ranked H W r) (hk : 4 ≤ k) (hR : r ≤ 2 ^ k)
    (hq : 0 ≤ q) (hu : 65536*k*q ≤ u) (hu' : u ≤ 1) :
    ∃ G, Covers G H ∧ u * bill q G ≤ (4/3*b₀)*q*loss (odds u) H W := by
  have ha : 4096*k*q ≤ u/16 := by linarith
  obtain ⟨G,hg,hp⟩ := local_price h (by omega : 0 < k) hr hR hq ha
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  exact ⟨G,hg,comparison hk (le_trans (by positivity) hu) hu' hq hb hp (by positivity)⟩

theorem local_loss [Fintype V] (h : LocalSystem H W D L Q b₀) (hb' : b₀ ≤ 3)
    (hr : ranked H W r) (hk : 4 ≤ k) (hR : r ≤ 2 ^ k) (hq : 0 < q)
    (hu : 65536*k*q ≤ u) (hu' : u ≤ 1) (ht : Heavy q (4*δ*q*W.card) H) :
    δ*u*W.card ≤ loss (odds u) H W := by
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  have hn : 0 ≤ u := le_trans (by positivity) hu
  have hl := loss_nonnegative hn hb
  obtain ⟨G,hg,hp⟩ := local_comparison h hr hk hR hq.le hu hu'
  have hx : (b₀:ℝ) ≤ 3 := by exact_mod_cast hb'
  apply le_of_mul_le_mul_left _ (show 0 < 4*q by positivity)
  calc
    _ = u*(4*δ*q*W.card) := by ring
    _ ≤ u * bill q G := mul_le_mul_of_nonneg_left (ht G hg) hn
    _ ≤ _ := hp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hq.le) hl



end
end Flagship.Containers.Routing
