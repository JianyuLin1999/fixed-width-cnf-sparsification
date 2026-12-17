import StaticApprox

/-!
# Activations inside a fixed sample after thinning
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {J : V → Graph V} {h₀ : ℝ} {c : ℝ}

theorem law_sdiff_card (X I : Finset V) (c : ℝ) :
    (law X c fun Y => ((Y \ I).card:ℝ)) = chance c * (X \ I).card := by
  induction X using Finset.induction_on with
  | empty => simp [law,op]
  | @insert v X hv ih =>
    rw [law_insert hv,ih]
    by_cases hi : v ∈ I
    · have he (Y : Finset V) : insert v Y \ I = Y \ I := by
        ext w
        simp only [mem_sdiff,mem_insert]
        grind
      simp only [he,ih]
      ring
    have e (Y : Finset V) (hy : Y ⊆ X) :
        (((insert v Y \ I).card):ℝ) = ((Y \ I).card:ℝ) + 1*1 := by
      have hm : insert v Y \ I = insert v (Y \ I) := by ext w; simp only [mem_sdiff,mem_insert]; grind
      rw [hm,card_insert_of_notMem (fun hw => hv (hy (sdiff_subset hw)))]
      push_cast
      ring
    rw [e X Subset.rfl,law_congr e,law_plus _ _ _ _ (fun _ => 1),law_const,ih]
    ring

theorem pressure_restricted (hj : Points W H J) (hx : X ⊆ W) (c : ℝ) :
    charge X c J = chance c * pressure X c J := by
  unfold pressure alerts
  rw [charge_eq,law_sum X (fun v Y => fired (J v) (insert v Y)),mul_sum]
  exact sum_congr rfl fun v hv => notice hv (fun E he => (hj.2 v (hx hv) E he).1) c

theorem static_pressure (h : Static H W J b) (hb : 0 ≤ b)
    (hr : Based H W) (hx : X ⊆ W) (hc : 0 ≤ c) :
    pressure X c J ≤ (1+b*chance c)*edits H X := by
  obtain ⟨I,hi,he⟩ := clean_exists hr X
  have hh := law_mono (W:=X) (a:=c) hc (fun _ hy => notified_bound h hb hx hy hi)
  rw [law_plus X c b (fun _ => ((X \ I).card:ℝ)) (fun Y => ((Y \ I).card:ℝ)),
    law_sdiff_card,law_const,he] at hh
  unfold pressure edits
  linarith



end
end Flagship.Containers.Routing
