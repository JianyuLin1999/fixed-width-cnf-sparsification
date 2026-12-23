import SoftArray

/-!
# Mixing a central atom with the average over all copies
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable [Fintype V] {i j : Index l}

omit [Fintype V] in
theorem pull_flag (μ : Average H) (f : Finset V → Finset U) (B : Graph U) :
    μ.eval (flag B ∘ f) = μ.eval (flag (pull H f B)) := by
  have h (E) (he : E ∈ H) : (flag B ∘ f) E = flag (pull H f B) E := by
    simp [flag,pull,he]
  exact le_antisymm (μ.mono fun _ he => (h _ he).le) (μ.mono fun _ he => (h _ he).ge)

def blend (μ : Average H) (n : ℕ) (hl : 0 < l) : Average (array H l) where
  eval :=
    { toFun := fun g => (g (center V l) +
        n * (∑ i : Index l, μ.eval (g ∘ entry i)) / (l*l)) / (n+1)
      map_add' := by
        intro g f
        have h (i : Index l) : μ.eval ((g + f) ∘ entry i) =
            μ.eval (g ∘ entry i) + μ.eval (f ∘ entry i) := map_add _ _ _
        simp only [h,Pi.add_apply,sum_add_distrib]
        ring
      map_smul' := by
        intro c g
        have h (i : Index l) : μ.eval ((c • g) ∘ entry i) = c * μ.eval (g ∘ entry i) :=
          map_smul _ c _
        simp only [h,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_sum]
        ring }
  one := by
    change (1 + n * (∑ _i : Index l, μ.eval (fun _ => 1)) / (l*l)) / (n+1) = 1
    simp only [μ.one,sum_const,card_univ,nsmul_eq_mul,mul_one,card_index,Nat.cast_mul]
    field_simp
    ring
  mono := by
    intro g f h
    change (g _ + _)/_ ≤ (f _ + _)/_
    refine div_le_div_of_nonneg_right (add_le_add (h _ (mem_insert_self _ _)) ?_) (by positivity)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by positivity)
    exact sum_le_sum fun i _ => μ.mono fun E he => h _ (member he i)

theorem blend_value (μ : Average H) (n : ℕ) (hl : 0 < l) (B : Graph (Site V l)) :
    (↑(n+1:ℕ):ℝ) * (blend μ n hl).eval (flag B) =
      flag B (center V l) + n * (∑ i : Index l, μ.eval (flag (pull H (entry i) B))) / (l*l) := by
  change _ * ((flag B (center V l) + n * (∑ i : Index l, μ.eval (flag B ∘ entry i)) /
    (l*l)) / (n+1)) = _
  simp only [pull_flag,Nat.cast_add,Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity)]

end
end Flagship.Containers.Routing.Soft.Families
