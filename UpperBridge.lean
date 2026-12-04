import DensityRate
import SparsificationLemma.Defs

/-! Converting an upstream list of sparse CNFs into an exact union on the
original numbered variables. An empty input clause is handled separately.
No hypothesis about how either formula is ordered or deduplicated is needed. -/
namespace ExactWidth.Upper
open Phase3.StandardModel Phase3.DensityRate Groundwork.Sparsify SparsificationLemma Filter

private def forget {n : ℕ} (l : Fin n × Bool) : PLit := (l.1.val, l.2)
private noncomputable def encC {n : ℕ} (c : Clause (Fin n)) : PCl := c.toList.map forget
private noncomputable def encF {n : ℕ} (F : Formula (Fin n)) : PFml := F.toList.map encC

private def idx {n : ℕ} (hn : 0<n) (x : ℕ) : Fin n := ⟨x % n, Nat.mod_lt _ hn⟩
private def decL {n : ℕ} (hn : 0<n) (l : PLit) : Fin n × Bool := (idx hn l.1, l.2)
private def decC {n : ℕ} (hn : 0<n) (c : PCl) : Clause (Fin n) := (c.map (decL hn)).toFinset
private def decF {n : ℕ} (hn : 0<n) (L : PFml) : Formula (Fin n) := (L.map (decC hn)).toFinset
private def liftAssignment {n : ℕ} (hn : 0<n) (v : Fin n → Bool) : ℕ → Bool := fun i => v (idx hn i)

private theorem enc_width {k n : ℕ} (F : Formula (Fin n))
    (hne : (∅ : Clause (Fin n)) ∉ F) (hw : ∀ c∈F, c.card≤k) : IsKCNF k n (encF F) := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨C, hC, rfl⟩
  have mem := Finset.mem_toList.mp hC
  refine ⟨?_, by simpa [encC] using hw C mem, ?_⟩
  · intro eq
    have ch : C=∅ := by simpa [encC] using eq
    exact hne (ch ▸ mem)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨l',_,rfl⟩
    exact l'.1.isLt

private theorem round_lit {n : ℕ} (hn : 0<n) (l : Fin n × Bool) : decL hn (forget l) = l := by
  rcases l with ⟨i,b⟩
  simp [decL, forget, idx, Nat.mod_eq_of_lt i.isLt]

private theorem enc_sat {n : ℕ} (hn : 0<n) (F : Formula (Fin n)) (v : Fin n→Bool) :
    models F v ↔ Sat (liftAssignment hn v) (encF F) := by
  constructor
  · intro h C mem
    rcases List.mem_map.mp mem with ⟨c, hc, rfl⟩
    obtain ⟨l,hl,hv⟩ := h c (Finset.mem_toList.mp hc)
    refine ⟨forget l, List.mem_map.mpr ⟨l, Finset.mem_toList.mpr hl,rfl⟩, ?_⟩
    change v (decL hn (forget l)).1 = (decL hn (forget l)).2
    simpa only [round_lit] using hv
  · intro h c hc
    obtain ⟨l, hl, hv⟩ := h (encC c) (List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩)
    rcases List.mem_map.mp hl with ⟨l', hl',rfl⟩
    change v (decL hn (forget l')).1 = (decL hn (forget l')).2 at hv
    exact ⟨l', Finset.mem_toList.mp hl', by simpa only [round_lit] using hv⟩

private theorem dec_sat {n : ℕ} (hn : 0<n) (L : PFml) (v : Fin n→Bool) :
    models (decF hn L) v ↔ Sat (liftAssignment hn v) L := by
  constructor
  · intro h C hc
    obtain ⟨l,hl,hv⟩ := h (decC hn C) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨C,hc,rfl⟩))
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    exact ⟨l',hl',hv⟩
  · intro h c hc
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨l,hl,hv⟩ := h C hC
    exact ⟨decL hn l,List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩),hv⟩

private theorem dec_width {k n : ℕ} (hn : 0<n) {L : PFml} (ok : IsKCNF k n L) :
    ∀ c∈decF hn L, c.card≤k := by
  intro c hc
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  exact (List.toFinset_card_le _).trans (by simpa using (ok C hC).2.1)

private theorem dec_occ {k n : ℕ} (hn : 0<n) {L : PFml} (ok : IsKCNF k n L)
    (l : Fin n × Bool) : literalCount (decF hn L) l ≤ occN L l.1.val := by
  let V := PaddedDescent.F.Mark.occ L l.1.val
  have sub : ((decF hn L).filter fun c => l∈c) ⊆ (V.map (decC hn)).toFinset := by
    intro c hc
    obtain ⟨hc,hl⟩ := Finset.mem_filter.mp hc
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨L', hL',he⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    have less := (ok C hC).2.2 L' hL'
    have first := congrArg (fun t : Fin n × Bool => t.1.val) he
    have varEq : L'.1=l.1.val := by simpa [decL,idx,Nat.mod_eq_of_lt less] using first
    have inOcc : C∈V := List.mem_filter.mpr ⟨hC,List.any_eq_true.mpr
      ⟨L',hL',by simpa using varEq⟩⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨C,inOcc,rfl⟩)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by simp [V,occN]))

/-- The imported algorithm works on lists and bounds occurrences of unsigned variables.
This transfer counts each signed literal in distinct clauses and permits overlapping
pieces. Inputs containing the empty clause have a cover with zero pieces. -/
theorem occurrence_of_outputs (k D : ℕ) (ε : ℝ)
    (sparse : ∀ n (φ : PFml), IsKCNF k n φ →
      ∃ fs : List PFml,
        (∀ G∈fs, IsKCNF k n G) ∧ ((fs.length:ℝ)≤(2:ℝ)^(ε*n)) ∧
        (∀ b, ExactlyOne b φ fs) ∧ (∀ G∈fs,∀ v,occN G v≤D)) :
    OccurrenceSparsifiesAt k D ε := by
  classical
  refine ⟨1,0,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro F _ _ hw
  by_cases hnil : (∅ : Clause (Fin n))∈F
  · refine ⟨0,fun o => Fin.elim0 o, ?_, fun o=>Fin.elim0 o, fun o=>Fin.elim0 o, ?_⟩
    · intro v
      simp only [Fin.exists_fin_zero,iff_false]
      intro bad
      obtain ⟨l,hl,_⟩:=bad ∅ hnil
      simp at hl
    · simpa using (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (ε*n))
  · obtain ⟨fs,valid,length,one,occ⟩ := sparse n (encF F) (enc_width F hnil hw)
    have pos : 0<n := hn
    let pieces := fun o : Fin fs.length => decF pos (fs.get o)
    refine ⟨fs.length,pieces,?_,?_,?_, by simpa using length⟩
    · intro v
      have h := one (liftAssignment pos v)
      rw [enc_sat pos F v]
      constructor
      · intro hv
        obtain ⟨i,hit,_⟩ := h.1 hv
        exact ⟨i,(dec_sat pos _ v).2 hit⟩
      · rintro ⟨i,hit⟩
        by_contra neg
        exact h.2 neg _ (fs.get_mem i) ((dec_sat pos _ v).1 hit)
    · intro i
      exact dec_width pos (valid _ (fs.get_mem i))
    · intro i l
      exact (dec_occ pos (valid _ (fs.get_mem i)) l).trans (occ _ (fs.get_mem i) _)
end ExactWidth.Upper
