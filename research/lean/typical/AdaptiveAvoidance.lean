import Descend

/-!
# Avoiding an arbitrary low-density list of forbidden sets
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a d : ℝ}

def threshold (h : ℕ) (a : ℝ) := (a/((h:ℝ)*2^h)) * (a/((h:ℝ)*2^h)/(4*h))^(h-1)

theorem threshold_pos (hh : 0 < h) (ha : 0 < a) : 0 < threshold h a := by
  unfold threshold
  positivity

def avoids (A F : Finset (Point n)) := A.filter (Free F)

theorem finite (hn : 0 < n) (ha : Uniform A j) (hj : 1 ≤ j)
    (hh : 0 < h) (hf : Uniform F h)
    (ha' : 0 < a) (ha'' : a ≤ 1/2) (hd : 0 ≤ d)
    (hm : Mixed H A h t d) (ht : h*u+h ≤ t) (ht' : t ≤ j)
    (hu : a^u ≤ d) (he : h*Real.exp (-2*j) ≤ d)
    (hF : F.card * (j:ℝ)^(h-1) ≤ threshold h a * (n:ℝ)^h) :
    ((1-a)^j - j*(10*bill j t^4*d))*A.card ≤ ((avoids A F).card:ℝ) := by
  by_cases hA : A.Nonempty
  · let c := a/((h:ℝ)*2^h)
    let b := c*n
    let x := c/(4*h)*n/j
    have cp : 0 < c := by unfold c; positivity
    have bp : 0 < b := by unfold b; positivity
    have xp : 0 < x := by unfold x; positivity
    have hc : 4*j*h*x ≤ b := by unfold x b; field_simp; exact le_rfl
    have hd' : h*b*2^h ≤ a*n := by unfold b c; field_simp; exact le_rfl
    have he' : (F.card:ℝ) ≤ b*x^(h-1) := by
      apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)^(h-1) by positivity)
      apply hF.trans_eq
      have hp : (n:ℝ)^h = n*(n:ℝ)^(h-1) := by
        rw [← pow_succ',show h-1+1 = h by omega]
      rw [hp,threshold]
      unfold b x c
      rw [div_pow _ (j:ℝ),mul_pow _ (n:ℝ)]
      field_simp
    obtain ⟨D,hD,hr,hl⟩ := prepare (H:=H) hn ha hj hh hf bp xp.le hc he' hd' he
    apply (survives hn hr hh ha hA ha'.le ha'' hd hm ht' ht hu hl).trans
    exact Nat.cast_le.mpr (card_le_card (show A.filter (Free D) ⊆ avoids A F from fun _ h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,free_sub hD (mem_filter.mp h).2⟩))
  simp [avoids,not_nonempty_iff_eq_empty.mp hA]

end
end Typical.Survival
