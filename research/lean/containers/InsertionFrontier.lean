import MatchingBalance
import MatchingLink
import LocalFrontier

/-!
# Sharp boundary of the exponential insertion criterion, including equality
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}


theorem positive_failure (hr : 2 ≤ r) (ha : 0 < a) (ha' : a < 1) (hg : gap r a ≤ 0)
    (hb : 0 < b) (u : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V) (p : ℝ) (A : Finset V),
      Good G r p a ∧ (∀ E ∈ G, E.card = r) ∧ p < b ∧ A.card = r/2 ∧
        u < load G p A (r-r/2) := by
  let i := r/2
  let j := r-i
  have hi : 0 < i := by unfold i;omega
  have hij : j = i ∨ j = i+1 := by unfold i j;omega
  have hj : 0 < j := by omega
  let c := min (min (b/2) (1/4)) (1-a)
  have hc : 0 < c := lt_min (lt_min (by positivity) (by norm_num)) (sub_pos.mpr ha')
  have hc' : c < 1/2 := by
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨m,n,p,hm,hp,hp',hu,h⟩ := Board.calibrate hi hij ha ha'.le hc hc' u
  have ht : a ≤ 1-p := by linarith only [hp'.trans (min_le_right _ _)]
  have hn : p < b := by
    have hh := hp'.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [hh,hb]
  have h' : a^i+a^j ≤ 1 := sub_nonpos.mp hg
  have he : i+j = r := by unfold i j;omega
  let v : Fin m := ⟨0,hm⟩
  refine ⟨Board.Point m i n j,inferInstance,inferInstance,Board.H m i n j,p,Board.L v,?_,
    fun E hE => (Board.uniform E hE).trans he,hn,Board.left_size v,hu.trans_le
      (Board.big v hj hp.le)⟩
  exact he ▸ Board.accepted hi hp (hp'.trans_lt hc') ha.le ht h' h

theorem failure (hr : 2 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1) (hg : gap r a ≤ 0)
    (hb : 0 < b) (u : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V) (p : ℝ) (A : Finset V),
      Good G r p a ∧ (∀ E ∈ G, E.card = r) ∧ p < b ∧ A.card = r/2 ∧
        u < load G p A (r-r/2) := by
  rcases ha.eq_or_lt with h|h
  · have h' : gap r (1/4) ≤ 0 := by
      have ht (i : ℕ) (hi : 0 < i) : (1/4:ℝ)^i ≤ 1/4 :=
        pow_le_of_le_one (by norm_num) (by norm_num) hi.ne'
      unfold gap
      linarith only [ht (r/2) (by omega),ht (r-r/2) (by omega)]
    obtain ⟨V,hf,hd,G,p,A,H,hG,hp,hA,hu⟩ :=
      positive_failure hr (by norm_num) (by norm_num) h' hb u
    refine ⟨V,hf,hd,G,p,A,⟨H.toLocal,H.pp,H.ps,ha,ha',?_⟩,hG,hp,hA,hu⟩
    intro B hl
    exact (pow_le_pow_left₀ ha (show a ≤ 1/4 by linarith) _).trans (H.tested B hl)
  have ht : a < 1 := ha'.lt_of_ne (by intro he;rw [he] at hg;norm_num [gap] at hg)
  exact positive_failure hr h ht hg hb u

theorem sharp (hr : 2 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    UniformLinks r a ↔ 0 < gap r a := by
  refine ⟨?_,uniform_of_positive (by omega)⟩
  rintro ⟨C,_,h⟩
  by_contra! hg
  obtain ⟨V,hf,hd,G,p,A,H,_,_,hA,hu⟩ :=
    failure hr ha ha' hg (by norm_num : (0:ℝ) < 1) (C^(r-r/2))
  exact hu.not_ge (h V G p H A _ (card_pos.mp (by omega)) (by omega))

end
end Flagship.Containers.Test
