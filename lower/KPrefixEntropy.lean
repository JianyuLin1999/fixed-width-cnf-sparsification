import CapEntropy
namespace ExactWidth.Prefix
open Finset Phase3.BlockOptions Phase9.LogPrefix
open scoped Classical
theorem count_colored {Ω : Type*} [Fintype Ω] [Nonempty Ω] {t : ℕ} {A : Type*} [Fintype A] (S : Finset (Word t A))
    (order : Ω → Order t) (good : Ω → Word t A → Finset (Fin t)) (q β L : ℝ) (qp : 0<q) (hp : 0<β) (h1 : β≤1)
    (cap : ∀ π,∀ w∈S,∀ i,((options S w (order π) i).card:ℝ) ≤ q)
    (localBound : ∀ π,∀ w∈S,∀ i∈good π w, ((options S w (order π) i).card:ℝ) ≤ β*q)
    (mean : (Fintype.card (Ω):ℝ)*(S.card:ℝ)*L ≤ ∑ π,∑ w∈S,((good π w).card:ℝ)) :
    (S.card:ℝ) ≤ q^t * β^L := by
  classical
  by_cases ne : S.Nonempty
  · let O : ℝ := Fintype.card Ω
    let N : ℝ := S.card
    have op : 0<O := by dsimp [O]; exact_mod_cast Fintype.card_pos
    have np : 0<N := by dsimp [N]; exact_mod_cast card_pos.mpr ne
    have lb : Real.log β≤0 := Real.log_nonpos hp.le h1
    have each (π) (w) (hw : w∈S) (i) :
        Real.log (options S w (order π) i).card ≤ Real.log q + if i∈good π w then Real.log β else 0 := by
      have on : 0<((options S w (order π) i).card:ℝ) := by
        exact_mod_cast card_pos.mpr (show (options S w (order π) i).Nonempty from
          ⟨w i,mem_filter.mpr ⟨mem_univ _,w,hw,rfl,fun _ _ => rfl⟩⟩)
      by_cases yes : i∈good π w
      · rw [if_pos yes,add_comm,←Real.log_mul hp.ne' qp.ne']
        exact Real.log_le_log on (localBound π w hw i yes)
      · rw [if_neg yes,add_zero]
        exact Real.log_le_log on (cap π w hw i)
    have fixed (π : Ω) : N*Real.log N ≤ N*((t:ℝ)*Real.log q)+(∑ w∈S,((good π w).card:ℝ))*Real.log β := by
      have entry (w) (hw : w∈S) :
          ∑ i,Real.log (options S w (order π) i).card ≤ (t:ℝ)*Real.log q+((good π w).card:ℝ)*Real.log β := by
        have h := sum_le_sum (s:=univ) (fun i _ => each π w hw i)
        simpa [sum_add_distrib,←sum_filter] using h
      have a := entropy_bound S (order π)
      rw [sum_comm] at a
      have b := a.trans (sum_le_sum entry)
      simpa [N,sum_add_distrib,sum_mul] using b
    have fin := sum_le_sum (s:=univ) (fun π _ => fixed π)
    simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,←sum_mul] at fin
    have scaled := mul_le_mul_of_nonpos_right mean lb
    have E : (O*N)*Real.log N ≤ (O*N)*((t:ℝ)*Real.log q+L*Real.log β) := by
      change O*(N*Real.log N) ≤ O*(N*((t:ℝ)*Real.log q))+(∑ π,∑ w∈S,((good π w).card:ℝ))*Real.log β at fin
      change _ ≤ (O*N*L)*Real.log β at scaled
      linarith only [fin,scaled]
    have z := le_of_mul_le_mul_left E (mul_pos op np)
    apply (Real.log_le_log_iff np (mul_pos (pow_pos qp _) (Real.rpow_pos_of_pos hp _))).mp
    rw [Real.log_mul (pow_ne_zero _ qp.ne') (Real.rpow_pos_of_pos hp _).ne',Real.log_pow,Real.log_rpow hp]
    exact z
  · rw [not_nonempty_iff_eq_empty.mp ne]; simp only [card_empty,Nat.cast_zero]; positivity

end ExactWidth.Prefix
