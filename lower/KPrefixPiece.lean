import KPrefixWitness
import KPrefixEntropy
import Charging

/-! Signed-CNF one-piece estimate for any scheme of marked orders with the
two stipulated finite masses. The concrete uniform coloring is instantiated
separately. -/
namespace ExactWidth.Prefix
open Finset Phase3.StandardModel Phase3.BlockOptions
open Phase9.LocalBarrier Phase9.MainBound
open ExactSparsification.Charging
open scoped Classical
set_option maxHeartbeats 850000
variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite property required of the sampled block alphabet. -/
def Sample (k : ℕ) (R : Finset (Finset V)) (β : ℝ) : Prop :=
  ∀ (K : Finset (Finset V)) (N : Finset V → Finset V),
    (∀ P∈K,P.card≤k-1 ∧ (N P).card≤k ∧ Disjoint P (N P)) →
    (level (V:=V) k).card ≤ 24*((level k).filter (fun e => ¬avoids K e)).card →
    ((R.filter (survives K N)).card:ℝ) ≤ β*R.card

private theorem indicator_sum {A : Type*} (U : Finset A) (P : A → Prop) :
    ∑ x∈U,hit (P x) = ((U.filter P).card : ℝ) := by
  classical
  simp [hit]

private theorem indicator_mono {p q : Prop} (h : p → q) : hit p ≤ hit q := by
  classical
  by_cases hp:p
  · simp [hit,hp,h hp]
  · by_cases hq:q <;> simp [hit,hp,hq]

/-- The finite charging argument is tied to the concrete output: the
event on the left activates its actual missing-edge witness and restricts
every extension of the same prefix. -/
theorem full_bound_marked {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (k : ℕ) (hk : 2≤k) (order : Ω → Order t) (mark : Ω → Fin t → Prop)
    (before : ∀ (m : Ω) {i j}, ¬ mark m j → mark m i → order m j < order m i)
    (marginal : ∀ i, ∑ m, ((Fintype.card Ω:ℝ)⁻¹)*hit (mark m i) = (1:ℝ)/(2*k))
    (single : ∀ i (U : Finset (Fin t)), i∈U → U.card≤k →
      (1:ℝ)/(4*k) ≤ ∑ m, ((Fintype.card Ω:ℝ)⁻¹)*hit (mark m i ∧ ∀ j∈U,j≠i → ¬mark m j))
    (H R : Finset (Finset V)) (G : Formula (Fin t × V))
    (edge : ∀ e∈H,e.card=k) (non : R.Nonempty) (nn : 0<(level (V:=V) k).card)
    (dense : (level (V:=V) k).card≤2*H.card)
    (budget : 4*G.card≤t*(level (V:=V) k).card)
    (wid : ∀ c∈G,c.card≤k) (sound : ∀ z,models G z → models (input t H) z)
    (β : ℝ) (bp : 0<β) (b1 : β≤1) (sample : Sample k R β) :
    ((accepted G R).card:ℝ) ≤ (R.card:ℝ)^t*β^((t:ℝ)/(24*k)) := by
  classical
  let S := accepted G R
  let raw := (level (V:=V) k).card
  let basis := unkept H G
  let O : ℝ := Fintype.card Ω
  let p : ℝ := 1/(2*(k:ℝ))
  let blocked (w : W t V) (m : Ω) (i : Fin t) :=
    (level (V:=V) k).filter (fun e => ¬avoids (kKeys k G w (order m) i) e)
  let hot (m : Ω) (w : W t V) := univ.filter fun i => raw ≤ 24*(blocked w m i).card
  have Op : 0<O := by dsimp [O]; exact_mod_cast (Fintype.card_pos (α:=Ω))
  have kp : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have rp : (0:ℝ)<raw := by exact_mod_cast nn
  have rs (w : W t V) (hw : w∈S) (i : Fin t) : w i∈R :=
    (Fintype.mem_piFinset.mp (mem_filter.mp hw).1) _
  have ok (w : W t V) (hw : w∈S) : models G (eval w) := (mem_filter.mp hw).2
  have reject (w : W t V) (i : Fin t) (e : Finset V) (he : e∈H) :
      ¬models G (eval (Function.update w i e)) := by
    intro g
    exact (input_spec H _).mp (sound _ g) i e he (by simp)
  have sv := charge H G (fun e he => card_pos.mp (by rw [edge e he]; omega))
  have td := Nat.mul_le_mul_left t dense
  have enough : t*raw ≤ 4*∑ i,(basis i).card := by
    change t*(level (V:=V) k).card≤4*∑ i,(unkept H G i).card
    nlinarith only [sv,budget,td]
  have contained (i : Fin t) : basis i ⊆ level k := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _,edge e (mem_filter.mp he).1⟩
  have count (w : W t V) (hw : w∈S) :
      O*((t:ℝ)/(24*k)) ≤ ∑ m,((hot m w).card:ℝ) := by
    have one (i : Fin t) (e : Finset V) (he : e∈basis i) :
        p/2 ≤ ∑ m, O⁻¹*hit (mark m i ∧ e∈blocked w m i) := by
      obtain ⟨eh,miss⟩ := mem_filter.mp he
      obtain ⟨c,hc,hi,sc,pe,small,disjoint,off⟩ :=
        kwitness k G w i e (ok w hw) (reject w i e eh) wid (edge e eh) miss
      calc
        p/2 = (1:ℝ)/(4*k) := by dsimp [p]; field_simp; ring
        _ ≤ _ := single i (scope c) hi sc
        _ ≤ _ := by
          apply sum_le_sum
          intro m _
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Op.le)
          apply indicator_mono
          rintro ⟨hm,other⟩
          refine ⟨hm,mem_filter.mpr ⟨contained i he,?_⟩⟩
          apply kactivate k G w (order m) i e c hc pe small disjoint off
          intro j hj
          by_cases ji : j=i
          · simp [ji]
          · exact (before m (other j hj ji) hm).le
    have missing : (t:ℝ) * raw / 4 ≤ ∑ i,((basis i).card:ℝ) := by
      have h : (t:ℝ)*raw ≤ 4*∑ i,((basis i).card:ℝ) := by exact_mod_cast enough
      linarith
    have co : p*t/12 ≤ ∑ m, O⁻¹*∑ i,hit (i∈hot m w) := by
      suffices hj : p*((univ : Finset (Fin t)).card:ℝ)/12 ≤ ∑ m, O⁻¹*∑ i,hit (i∈hot m w) by simpa using hj
      apply expected_good (univ : Finset Ω) (univ : Finset (Fin t)) basis (fun _=>O⁻¹) raw p mark
          (fun m i => i∈hot m w) (fun m i e => e∈blocked w m i)
          (fun _ _ => inv_nonneg.mpr Op.le) rp (by dsimp [p]; positivity)
          (by simpa using missing) (fun i _ => by exact_mod_cast card_le_card (contained i))
          (fun i _ => marginal i) (fun i _ e h => one i e h)
      intro m _ i _ _ nothot
      calc
        _ ≤ ((blocked w m i).card:ℝ) := by
          rw [indicator_sum]
          apply Nat.cast_le.mpr
          apply card_le_card
          exact fun x hx => ((@Finset.mem_filter _ (· ∈blocked w m i)
            (fun y => Classical.propDecidable (y∈blocked w m i)) (basis i) x).mp hx).2
        _ ≤ (raw:ℝ)/24 := by
          have ih : ¬ raw ≤ 24*(blocked w m i).card := by simpa [hot] using nothot
          have le : 24*(blocked w m i).card ≤ raw := by omega
          have leR : (24:ℝ)*(blocked w m i).card ≤ raw := by exact_mod_cast le
          linarith only [leR]
    have ic (m : Ω) : (∑ i,hit (i∈hot m w))=((hot m w).card:ℝ) := by
      simpa using indicator_sum (univ : Finset (Fin t)) (· ∈hot m w)
    simp_rw [ic] at co
    rw [←mul_sum] at co
    have eq : (t:ℝ)/(24*k) = p*t/12 := by dsimp [p]; field_simp; ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_left co Op.le).trans_eq (by rw [←mul_assoc,mul_inv_cancel₀ Op.ne',one_mul])
  have cap (m : Ω) (w : W t V) (_ : w∈S) (i : Fin t) : ((options S w (order m) i).card:ℝ) ≤ R.card := by
    exact_mod_cast card_le_card (show options S w (order m) i ⊆ R from fun _ hz => by
      obtain ⟨v,hv,vi,_⟩ : ∃ v∈S, v i=_ ∧ ∀ j,(order m) j<(order m) i → v j=w j := by simpa [options] using hz
      exact vi ▸ rs v hv i)
  have localBound (m : Ω) (w : W t V) (_ : w∈S) (i : Fin t) (hi : i∈hot m w) :
      ((options S w (order m) i).card:ℝ) ≤ β*R.card := by
    obtain ⟨N,valid,bnd⟩ := krepresentative_options k G w (order m) i S R rs ok wid
    exact (show ((options S w (order m) i).card:ℝ)≤((R.filter (survives (kKeys k G w (order m) i) N)).card:ℝ) by
      exact_mod_cast card_le_card bnd).trans (sample _ N valid (mem_filter.mp hi).2)
  have mean : O*(S.card:ℝ)*((t:ℝ)/(24*k)) ≤ ∑ m,∑ w∈S,((hot m w).card:ℝ) := by
    have sum := sum_le_sum count
    rw [sum_const,sum_comm] at sum
    simpa [nsmul_eq_mul,mul_left_comm,mul_assoc] using sum
  exact count_colored S order hot R.card β ((t:ℝ)/(24*k)) (by exact_mod_cast card_pos.mpr non)
    bp b1 cap localBound mean

end ExactWidth.Prefix
