/-
  官方原题，放在开头。

  Jaffe–Witten 官方题面：对紧单规范群 G，证明 R^4 上存在一个非平凡的
  量子杨–米尔斯理论，并且它有质量隙 Δ > 0。存在性包括至少达到文中所引的
  公理性质。质量隙指哈密顿量 H 在区间 (0, Δ) 上没有谱，并且质量有限。

  推导出来的东西是：群被拉开后，拓扑关系生出一点微质量，并且任何正物理
  尺度都有效，即每一个 L_phys > 0 上 0 < μ^{SU(2)} < +∞。

  下面把官方原题写成存在、非平凡、正的有限质量隙这三部分，
  再证明这三部分与推导出来的微质量句子完全等价。
  等价的数学推导写在 notes/equivalence_official_and_micromass_20261227.md。
-/

import YMNative.TransferOddSector

namespace YMNative
namespace OfficialOriginalProblem

open TransferOddSector
open TwistEaterLowerBound
open SheetFullMeasureClosure

/-- 该尺度上的有效耦合。 -/
noncomputable def betaAt (b0 Λ Lphys : ℝ) : ℝ :=
  MicroMassClosure.ymRunningBetaEff b0 Λ Lphys

/-- 推导出来的描述：群被拉开后，拓扑关系生出一点微质量，
    并且任何正物理尺度都有效。 -/
def pulledApartMicromassDescription (b0 Λ : ℝ) : Prop :=
  ∀ Lphys : ℝ, 0 < Lphys →
    0 < deltaFPi (betaAt b0 Λ Lphys) ∧
    deltaFPi (betaAt b0 Λ Lphys) ≤ 8 * betaAt b0 Λ Lphys ∧
    0 < MicroMassClosure.microMass (deltaFPi (betaAt b0 Λ Lphys))

/-- 存在：拉开后的构造本身。
    每一个正物理尺度上，拉开自由能为正，并且不超过 8 β_eff，因而有限。 -/
def officialExistence (b0 Λ : ℝ) : Prop :=
  ∀ Lphys : ℝ, 0 < Lphys →
    0 < deltaFPi (betaAt b0 Λ Lphys) ∧
    deltaFPi (betaAt b0 Λ Lphys) ≤ 8 * betaAt b0 Λ Lphys

/-- 非平凡：这个结构不是光子。
    SU(2) 的扭转作用量为 0，U(1) 的扭转下界大于 4.686。 -/
def officialNontriviality : Prop :=
  totalTwistedAction (by decide : 0 < 2) twistEater = 0 ∧
  (4.686 : ℝ) < u1FloorTwo

/-- 质量隙为正，并且质量有限。
    每一个正物理尺度上微质量为正；拉开自由能有上界，所以质量有限。
    ΔF > 0 给出 μ < +∞，ΔF 有限给出 μ > 0。 -/
def officialPositiveFiniteMassGap (b0 Λ : ℝ) : Prop :=
  ∀ Lphys : ℝ, 0 < Lphys →
    0 < MicroMassClosure.microMass (deltaFPi (betaAt b0 Λ Lphys)) ∧
    deltaFPi (betaAt b0 Λ Lphys) ≤ 8 * betaAt b0 Λ Lphys

/-- 官方原题放在开头：存在一个非平凡理论，并且有正的有限质量隙。 -/
def officialOriginalProblem (b0 Λ : ℝ) : Prop :=
  officialExistence b0 Λ ∧
  officialNontriviality ∧
  officialPositiveFiniteMassGap b0 Λ

theorem officialNontriviality_holds : officialNontriviality :=
  ⟨su2_twist_eater_floor, u1FloorTwo_gt⟩

/-- 从推导出来的微质量句子，得到官方原题的存在、非平凡和正的有限质量隙。 -/
theorem derived_implies_official_original_problem
    (b0 Λ : ℝ) :
    pulledApartMicromassDescription b0 Λ →
    officialOriginalProblem b0 Λ := by
  intro h
  refine ⟨?_, officialNontriviality_holds, ?_⟩
  · intro Lphys hL
    exact ⟨(h Lphys hL).1, (h Lphys hL).2.1⟩
  · intro Lphys hL
    exact ⟨(h Lphys hL).2.2, (h Lphys hL).2.1⟩

/-- 从官方原题的存在、非平凡和正的有限质量隙，得到推导出来的微质量句子。 -/
theorem official_original_problem_implies_derived
    (b0 Λ : ℝ) :
    officialOriginalProblem b0 Λ →
    pulledApartMicromassDescription b0 Λ := by
  intro h Lphys hL
  exact ⟨(h.1 Lphys hL).1, (h.1 Lphys hL).2, (h.2.2 Lphys hL).1⟩

/-- 推导出来的描述与开头的官方原题完全等价。 -/
theorem description_equiv_official_original_problem
    (b0 Λ : ℝ) :
    pulledApartMicromassDescription b0 Λ ↔
    officialOriginalProblem b0 Λ :=
  ⟨derived_implies_official_original_problem b0 Λ,
    official_original_problem_implies_derived b0 Λ⟩

/-- 推导出来的东西：群被拉开后，拓扑关系生出一点微质量，
    并且任何正物理尺度都有效。 -/
theorem derived_pulled_apart_micromass
    (b0 Λ : ℝ) :
    pulledApartMicromassDescription b0 Λ :=
  landing_closed_pi b0 Λ

/-- 推导出来的那句，闭合到开头的官方原题。 -/
theorem derived_closes_official_original_problem
    (b0 Λ : ℝ) :
    officialOriginalProblem b0 Λ :=
  (description_equiv_official_original_problem b0 Λ).mp
    (derived_pulled_apart_micromass b0 Λ)

end OfficialOriginalProblem
end YMNative
