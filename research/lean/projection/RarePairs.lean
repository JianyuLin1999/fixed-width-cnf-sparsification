import ThinSets

/-!
# Rare pairs for an arbitrary finite subset of solutions
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X E L R : Type} {K J χ : ℝ} {B C : ℕ}

theorem half (T : Finset X) (w : X → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x)
    (hk : 0 < K) (hm : 2*(∑ x ∈ T, w x) ≤ K*T.card) :
    (T.card:ℝ) ≤ 2*((T.filter fun x => w x ≤ K).card:ℝ) := by
  let D := T.filter fun x => ¬w x ≤ K
  have hs : (D.card:ℝ)*K ≤ ∑ x ∈ T, w x := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=w) fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hw x hx)
  have he : ((T.filter fun x => w x ≤ K).card:ℝ) + D.card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=T) (fun x => w x ≤ K)
  apply le_of_mul_le_mul_right _ hk
  linarith only [hm,hs,congrArg (fun c => c*K) he]

def rare [Fintype E] [DecidableEq E] (f : X → Finset E) (T : Finset X) (χ : ℝ) :=
  univ.filter fun e => ((T.filter fun x => e ∈ f x).card:ℝ) ≤ χ*T.card

theorem swap_hits [DecidableEq E] (f : X → Finset E) (T : Finset X) (G : Finset E) :
    ∑ x ∈ T, ((G ∩ f x).card:ℝ) =
      ∑ e ∈ G, ((T.filter fun x => e ∈ f x).card:ℝ) := by
  have h (x) : ((G ∩ f x).card:ℝ) = ∑ e ∈ G, if e ∈ f x then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem rare_mean [Fintype E] [DecidableEq E] (f : X → Finset E) (T : Finset X) {G : Finset E}
    (hg : G ⊆ rare f T χ) :
    ∑ x ∈ T, ((G ∩ f x).card:ℝ) ≤ G.card*(χ*T.card) := by
  rw [swap_hits]
  refine (sum_le_sum fun e he => (mem_filter.mp (hg he)).2).trans ?_
  rw [sum_const,nsmul_eq_mul]

variable [Fintype L] [Fintype R] [Nonempty L] {ρ θ η β : ℝ}

theorem sparse (A : X → Finset L) (Z : X → Finset R) {S T : Finset X}
    (hc : Caps L R B C J) (hj : 0 < J) (hr : 0 < ρ) (hr' : 4*ρ ≤ 1)
    (hs : Spread A Z S ρ η β) (hb : 0 ≤ β) (ht : T ⊆ S)
    (hθ : 0 < θ) (hχ : 0 < χ) (hy : θ*size R ≤ η)
    (hl : θ*(ρ*B)*short (ρ*B) R+2*χ*J ≤ θ*(ρ*B)*η)
    (hm : 2*(Typical.volume (Fintype.card L) (short (ρ*B) R):ℝ)*(β*S.card) < T.card) :
    Sparse (rare (incid A Z) T χ) ρ J := by
  by_contra h
  obtain ⟨G,hg,hj',hwide⟩ := wide_core hc hr hr' h
  have hz := mul_pos hr (Nat.cast_pos (α:=ℝ) |>.mpr hc.pos)
  have hm₁ := rare_mean (incid A Z) T hg
  have hm₂ := hm₁.trans (mul_le_mul_of_nonneg_right hj' (by positivity))
  have hh := half T (fun x => ((conflict G (A x) (Z x)).card:ℝ))
    (fun _ _ => by positivity) (show 0 < 2*χ*J by positivity) (by
      change 2*(∑ x ∈ T, ((G ∩ incid A Z x).card:ℝ)) ≤ _
      linarith only [hm₂])
  have hu := few A Z ht hb hs hwide hθ hz hy hl
  linarith only [hh,hu,hm]

end
end Robust
