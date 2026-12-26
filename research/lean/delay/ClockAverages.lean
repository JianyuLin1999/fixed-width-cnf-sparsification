import ClockProduct

/-!
# Forcing, thinning and densities under product laws
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
theorem avg_mul (W : Finset V) (p : V → ℝ) (x : ℝ) (f : Finset V → ℝ) :
    avg W p (fun X => f X * x) = avg W p f * x := by
  simp only [mul_comm _ x,avg_scale]

theorem avg_minus (W : Finset V) (p : V → ℝ) (f g : Finset V → ℝ) :
    avg W p (fun X => f X - g X) = avg W p f - avg W p g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_div (W : Finset V) (p : V → ℝ) (x : ℝ) (f : Finset V → ℝ) :
    avg W p (fun X => f X / x) = avg W p f / x := by
  simp only [div_eq_mul_inv,avg_mul]

theorem avg_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ X ⊆ W, 0 ≤ f X) :
    0 ≤ avg W p f := by
  simpa using avg_le (f:=fun _ => 0) hp hp' hf

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (hfg : ∀ X ⊆ W, f X ≤ x) :
    avg W p f ≤ x := by
  simpa using avg_le (g:=fun _ => x) hp hp' hfg

theorem avg_below (hp : 0 ≤ p) (hp' : p ≤ 1) (hfg : ∀ X ⊆ W, x ≤ f X) :
    x ≤ avg W p f := by
  simpa using avg_le (f:=fun _ => x) hp hp' hfg

theorem avg_repeat (W : Finset V) (a b : V → ℝ) (f : Finset V → ℝ) :
    avg W a (fun X => avg X b f) = avg W (a*b) f := by
  classical
  induction W using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i W hi ih =>
    have he : (avg W a fun X => avg (insert i X) b f) =
        (1-b i)*avg W (a*b) f+b i*avg W (a*b) (fun X => f (insert i X)) := by
      rw [←ih f,←ih (fun X => f (insert i X)),←avg_lin]
      exact avg_congr (fun X hx => avg_insert (fun h => hi (hx h)) b f) a
    rw [avg_insert hi,avg_insert hi,he,ih f,Pi.mul_apply]
    ring

theorem avg_pin [DecidableEq V] (hs : S ⊆ W) (p : V → ℝ) (f : Finset V → ℝ) :
    avg W p (fun X => if S ⊆ X then f X else 0) =
      (∏ i ∈ S, p i) * avg W p (fun X => f (S ∪ X)) := by
  induction W using Finset.induction_on generalizing S f with
  | empty =>
    have : S = ∅ := subset_empty.mp hs
    simp [this]
  | @insert i W hi ih =>
    rw [avg_insert hi,avg_insert hi]
    by_cases hv : i ∈ S
    · let T := S.erase i
      have he : S = insert i T := (insert_erase hv).symm
      have ht : T ⊆ W := by
        intro a ha
        obtain ⟨hn,hm⟩ := mem_erase.mp ha
        exact (mem_insert.mp (hs hm)).resolve_left hn
      have hn : i ∉ T := notMem_erase _ _
      have h0 : avg W p (fun X => if S ⊆ X then f X else 0) = 0 := by
        conv_rhs => rw [← avg_const W p 0]
        apply avg_congr
        intro X hx
        exact if_neg (fun h : S ⊆ X => hi (hx (h hv)))
      rw [h0,he,prod_insert hn]
      have hcond (X : Finset V) : insert i T ⊆ insert i X ↔ T ⊆ X := by
        simp only [insert_subset_iff,mem_insert_self,true_and]
        exact ⟨fun hh a ha => (mem_insert.mp (hh ha)).resolve_left
          (fun he => hn (he ▸ ha)),fun hh => hh.trans (subset_insert _ _)⟩
      simp only [hcond,insert_union,union_insert,insert_idem]
      rw [ih ht (fun X => f (insert i X))]
      ring
    have ht : S ⊆ W := fun a ha =>
      (mem_insert.mp (hs ha)).resolve_left (fun e => hv (e ▸ ha))
    have hcond (X : Finset V) : S ⊆ insert i X ↔ S ⊆ X :=
      ⟨fun hh a ha => (mem_insert.mp (hh ha)).resolve_left
        (fun e => hv (e ▸ ha)),fun hh => hh.trans (subset_insert _ _)⟩
    simp only [hcond,union_insert]
    rw [ih ht f,ih ht (fun X => f (insert i X))]
    ring

def ex (W : Finset V) (p : V → ℝ) (f h : Finset V → ℝ) :=
  avg W p (fun X => f X * h X)

structure Density (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) : Prop where
  pos : 0 ≺ p
  small : p ≺ 1
  nn : ∀ X ⊆ W, 0 ≤ f X
  one : avg W p f = 1

theorem ex_congr (he : ∀ X ⊆ W, 0 < f X → g X = h X) (hf : Density W p f) :
    ex W p f g = ex W p f h := by
  refine avg_congr (fun X hx => ?_) p
  rcases (hf.nn X hx).eq_or_lt with he'|he'
  · rw [←he',zero_mul,zero_mul]
  rw [he X hx he']

theorem Density.le (hf : Density W p f) (hgh : ∀ X ⊆ W, 0 < f X → g X ≤ h X) :
    ex W p f g ≤ ex W p f h := by
  apply avg_le hf.pos.le hf.small.le
  intro X hx
  rcases (hf.nn X hx).eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hgh X hx he) he.le

theorem Density.const (hf : Density W p f) (x : ℝ) : ex W p f (fun _ => x) = x := by
  rw [ex,avg_mul,hf.one,one_mul]

theorem Density.lower (hf : Density W p f) (hx : ∀ X ⊆ W, 0 < f X → x ≤ h X) :
    x ≤ ex W p f h := (hf.const x) ▸ hf.le (g:=fun _ => x) hx

theorem Density.upper (hf : Density W p f) (hx : ∀ X ⊆ W, 0 < f X → g X ≤ x) :
    ex W p f g ≤ x := (hf.const x) ▸ hf.le (h:=fun _ => x) hx

theorem Density.positive (hf : Density W p f) (hg : ∀ X ⊆ W, 0 < f X → 0 < g X) :
    0 < ex W p f g := by
  obtain ⟨X,hX,hp⟩ : ∃ X, X ⊆ W ∧ 0 < f X := by
    by_contra! hx
    have := avg_mono hf.pos.le hf.small.le hx
    linarith [hf.one]
  apply sum_pos'
  · exact fun Y hy => mul_nonneg (cell_pos hf.pos hf.small W Y).le
      (by
        dsimp only
        rcases (hf.nn Y (mem_powerset.mp hy)).eq_or_lt with he|he
        · rw [←he,zero_mul]
        exact (mul_pos he (hg Y (mem_powerset.mp hy) he)).le)
  exact ⟨X,mem_powerset.mpr hX,mul_pos (cell_pos hf.pos hf.small W X)
    (mul_pos hp (hg X hX hp))⟩

theorem ex_plus (W : Finset V) (p : V → ℝ) (f g h : Finset V → ℝ) :
    ex W p f (fun X => g X + h X) = ex W p f g + ex W p f h := by
  simp only [ex,mul_add,avg_plus]

theorem ex_minus (W : Finset V) (p : V → ℝ) (f g h : Finset V → ℝ) :
    ex W p f (fun X => g X - h X) = ex W p f g - ex W p f h := by
  simp only [ex,mul_sub,avg_minus]

theorem ex_scale (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) (x : ℝ) (g : Finset V → ℝ) :
    ex W p f (fun X => x * g X) = x * ex W p f g := by
  simp only [ex,←avg_scale]
  exact avg_congr (fun _ _ => mul_left_comm _ _ _) p

theorem ex_mul (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) (x : ℝ) (g : Finset V → ℝ) :
    ex W p f (fun X => g X * x) = ex W p f g * x := by
  simp only [ex,←mul_assoc,avg_mul]

theorem ex_div (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) (x : ℝ) (g : Finset V → ℝ) :
    ex W p f (fun X => g X / x) = ex W p f g / x := by
  simp only [ex,←mul_div_assoc,avg_div]

theorem ex_sum (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) (J : Finset I)
    (φ : Finset V → I → ℝ) :
    ex W p f (fun X => ∑ j ∈ J, φ X j) = ∑ j ∈ J, ex W p f (fun X => φ X j) := by
  simp only [ex,avg,mul_sum]
  rw [sum_comm]

theorem avg_ex (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) : ex W p (fun _ => 1) f =
    avg W p f := by simp [ex]

end
end Flagship.Containers.Routing.Vertex
