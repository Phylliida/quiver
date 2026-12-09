import QuiverMutation.COQ3.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 125–149 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_125 : Fin 9 → Mat 9 := ![e7C_123, e7C_165, e7C_228, e7C_214, e7C_55, e7C_214, e7C_228, e7C_165, e7C_238]
def e7Kt_125 : Fin 9 → Fin 9 → ℕ := ![e7K_123, e7K_165, e7K_228, e7K_214, e7K_55, e7K_214, e7K_228, e7K_165, e7K_238]
theorem e7ok_125 : CheckData e7C_125 e7K_125 e7P_125 e7G_125 e7Ct_125 e7Kt_125 e7Q_125 e7H_125 := by
  decide +kernel
theorem e7ca_125 : e7cert.CheckAt ⟨125, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_125
def e7Ct_126 : Fin 9 → Mat 9 := ![e7C_56, e7C_168, e7C_183, e7C_60, e7C_239, e7C_60, e7C_183, e7C_168, e7C_55]
def e7Kt_126 : Fin 9 → Fin 9 → ℕ := ![e7K_56, e7K_168, e7K_183, e7K_60, e7K_239, e7K_60, e7K_183, e7K_168, e7K_55]
theorem e7ok_126 : CheckData e7C_126 e7K_126 e7P_126 e7G_126 e7Ct_126 e7Kt_126 e7Q_126 e7H_126 := by
  decide +kernel
theorem e7ca_126 : e7cert.CheckAt ⟨126, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_126
def e7Ct_127 : Fin 9 → Mat 9 := ![e7C_183, e7C_240, e7C_56, e7C_113, e7C_241, e7C_151, e7C_242, e7C_174, e7C_121]
def e7Kt_127 : Fin 9 → Fin 9 → ℕ := ![e7K_183, e7K_240, e7K_56, e7K_113, e7K_241, e7K_151, e7K_242, e7K_174, e7K_121]
theorem e7ok_127 : CheckData e7C_127 e7K_127 e7P_127 e7G_127 e7Ct_127 e7Kt_127 e7Q_127 e7H_127 := by
  decide +kernel
theorem e7ca_127 : e7cert.CheckAt ⟨127, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_127
def e7Ct_128 : Fin 9 → Mat 9 := ![e7C_243, e7C_173, e7C_241, e7C_215, e7C_56, e7C_215, e7C_241, e7C_173, e7C_124]
def e7Kt_128 : Fin 9 → Fin 9 → ℕ := ![e7K_243, e7K_173, e7K_241, e7K_215, e7K_56, e7K_215, e7K_241, e7K_173, e7K_124]
theorem e7ok_128 : CheckData e7C_128 e7K_128 e7P_128 e7G_128 e7Ct_128 e7Kt_128 e7Q_128 e7H_128 := by
  decide +kernel
theorem e7ca_128 : e7cert.CheckAt ⟨128, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_128
def e7Ct_129 : Fin 9 → Mat 9 := ![e7C_57, e7C_185, e7C_84, e7C_244, e7C_135, e7C_57, e7C_245, e7C_246, e7C_135]
def e7Kt_129 : Fin 9 → Fin 9 → ℕ := ![e7K_57, e7K_185, e7K_84, e7K_244, e7K_135, e7K_57, e7K_245, e7K_246, e7K_135]
theorem e7ok_129 : CheckData e7C_129 e7K_129 e7P_129 e7G_129 e7Ct_129 e7Kt_129 e7Q_129 e7H_129 := by
  decide +kernel
theorem e7ca_129 : e7cert.CheckAt ⟨129, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_129
def e7Ct_130 : Fin 9 → Mat 9 := ![e7C_245, e7C_186, e7C_85, e7C_216, e7C_61, e7C_132, e7C_57, e7C_247, e7C_248]
def e7Kt_130 : Fin 9 → Fin 9 → ℕ := ![e7K_245, e7K_186, e7K_85, e7K_216, e7K_61, e7K_132, e7K_57, e7K_247, e7K_248]
theorem e7ok_130 : CheckData e7C_130 e7K_130 e7P_130 e7G_130 e7Ct_130 e7Kt_130 e7Q_130 e7H_130 := by
  decide +kernel
theorem e7ca_130 : e7cert.CheckAt ⟨130, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_130
def e7Ct_131 : Fin 9 → Mat 9 := ![e7C_246, e7C_164, e7C_77, e7C_184, e7C_62, e7C_59, e7C_249, e7C_57, e7C_246]
def e7Kt_131 : Fin 9 → Fin 9 → ℕ := ![e7K_246, e7K_164, e7K_77, e7K_184, e7K_62, e7K_59, e7K_249, e7K_57, e7K_246]
theorem e7ok_131 : CheckData e7C_131 e7K_131 e7P_131 e7G_131 e7Ct_131 e7Kt_131 e7Q_131 e7H_131 := by
  decide +kernel
theorem e7ca_131 : e7cert.CheckAt ⟨131, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_131
def e7Ct_132 : Fin 9 → Mat 9 := ![e7C_250, e7C_187, e7C_86, e7C_213, e7C_63, e7C_58, e7C_130, e7C_251, e7C_250]
def e7Kt_132 : Fin 9 → Fin 9 → ℕ := ![e7K_250, e7K_187, e7K_86, e7K_213, e7K_63, e7K_58, e7K_130, e7K_251, e7K_250]
theorem e7ok_132 : CheckData e7C_132 e7K_132 e7P_132 e7G_132 e7Ct_132 e7Kt_132 e7Q_132 e7H_132 := by
  decide +kernel
theorem e7ca_132 : e7cert.CheckAt ⟨132, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_132
def e7Ct_133 : Fin 9 → Mat 9 := ![e7C_133, e7C_188, e7C_87, e7C_189, e7C_64, e7C_252, e7C_134, e7C_58, e7C_133]
def e7Kt_133 : Fin 9 → Fin 9 → ℕ := ![e7K_133, e7K_188, e7K_87, e7K_189, e7K_64, e7K_252, e7K_134, e7K_58, e7K_133]
theorem e7ok_133 : CheckData e7C_133 e7K_133 e7P_133 e7G_133 e7Ct_133 e7Kt_133 e7Q_133 e7H_133 := by
  decide +kernel
theorem e7ca_133 : e7cert.CheckAt ⟨133, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_133
def e7Ct_134 : Fin 9 → Mat 9 := ![e7C_134, e7C_133, e7C_59, e7C_135, e7C_65, e7C_135, e7C_59, e7C_133, e7C_134]
def e7Kt_134 : Fin 9 → Fin 9 → ℕ := ![e7K_134, e7K_133, e7K_59, e7K_135, e7K_65, e7K_135, e7K_59, e7K_133, e7K_134]
theorem e7ok_134 : CheckData e7C_134 e7K_134 e7P_134 e7G_134 e7Ct_134 e7Kt_134 e7Q_134 e7H_134 := by
  decide +kernel
theorem e7ca_134 : e7cert.CheckAt ⟨134, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_134
def e7Ct_135 : Fin 9 → Mat 9 := ![e7C_129, e7C_189, e7C_89, e7C_239, e7C_60, e7C_129, e7C_249, e7C_252, e7C_134]
def e7Kt_135 : Fin 9 → Fin 9 → ℕ := ![e7K_129, e7K_189, e7K_89, e7K_239, e7K_60, e7K_129, e7K_249, e7K_252, e7K_134]
theorem e7ok_135 : CheckData e7C_135 e7K_135 e7P_135 e7G_135 e7Ct_135 e7Kt_135 e7Q_135 e7H_135 := by
  decide +kernel
theorem e7ca_135 : e7cert.CheckAt ⟨135, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_135
def e7Ct_136 : Fin 9 → Mat 9 := ![e7C_61, e7C_155, e7C_73, e7C_183, e7C_249, e7C_139, e7C_60, e7C_138, e7C_62]
def e7Kt_136 : Fin 9 → Fin 9 → ℕ := ![e7K_61, e7K_155, e7K_73, e7K_183, e7K_249, e7K_139, e7K_60, e7K_138, e7K_62]
theorem e7ok_136 : CheckData e7C_136 e7K_136 e7P_136 e7G_136 e7Ct_136 e7Kt_136 e7Q_136 e7H_136 := by
  decide +kernel
theorem e7ca_136 : e7cert.CheckAt ⟨136, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_136
def e7Ct_137 : Fin 9 → Mat 9 := ![e7C_62, e7C_146, e7C_69, e7C_168, e7C_252, e7C_62, e7C_139, e7C_60, e7C_64]
def e7Kt_137 : Fin 9 → Fin 9 → ℕ := ![e7K_62, e7K_146, e7K_69, e7K_168, e7K_252, e7K_62, e7K_139, e7K_60, e7K_64]
theorem e7ok_137 : CheckData e7C_137 e7K_137 e7P_137 e7G_137 e7Ct_137 e7Kt_137 e7Q_137 e7H_137 := by
  decide +kernel
theorem e7ca_137 : e7cert.CheckAt ⟨137, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_137
def e7Ct_138 : Fin 9 → Mat 9 := ![e7C_138, e7C_190, e7C_90, e7C_217, e7C_247, e7C_139, e7C_136, e7C_61, e7C_138]
def e7Kt_138 : Fin 9 → Fin 9 → ℕ := ![e7K_138, e7K_190, e7K_90, e7K_217, e7K_247, e7K_139, e7K_136, e7K_61, e7K_138]
theorem e7ok_138 : CheckData e7C_138 e7K_138 e7P_138 e7G_138 e7Ct_138 e7Kt_138 e7Q_138 e7H_138 := by
  decide +kernel
theorem e7ca_138 : e7cert.CheckAt ⟨138, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_138
def e7Ct_139 : Fin 9 → Mat 9 := ![e7C_137, e7C_191, e7C_91, e7C_212, e7C_251, e7C_63, e7C_136, e7C_138, e7C_61]
def e7Kt_139 : Fin 9 → Fin 9 → ℕ := ![e7K_137, e7K_191, e7K_91, e7K_212, e7K_251, e7K_63, e7K_136, e7K_138, e7K_61]
theorem e7ok_139 : CheckData e7C_139 e7K_139 e7P_139 e7G_139 e7Ct_139 e7Kt_139 e7Q_139 e7H_139 := by
  decide +kernel
theorem e7ca_139 : e7cert.CheckAt ⟨139, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_139
def e7Ct_140 : Fin 9 → Mat 9 := ![e7C_253, e7C_112, e7C_192, e7C_254, e7C_67, e7C_66, e7C_255, e7C_256, e7C_92]
def e7Kt_140 : Fin 9 → Fin 9 → ℕ := ![e7K_253, e7K_112, e7K_192, e7K_254, e7K_67, e7K_66, e7K_255, e7K_256, e7K_92]
theorem e7ok_140 : CheckData e7C_140 e7K_140 e7P_140 e7G_140 e7Ct_140 e7Kt_140 e7Q_140 e7H_140 := by
  decide +kernel
theorem e7ca_140 : e7cert.CheckAt ⟨140, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_140
def e7Ct_141 : Fin 9 → Mat 9 := ![e7C_157, e7C_110, e7C_193, e7C_157, e7C_68, e7C_257, e7C_66, e7C_258, e7C_93]
def e7Kt_141 : Fin 9 → Fin 9 → ℕ := ![e7K_157, e7K_110, e7K_193, e7K_157, e7K_68, e7K_257, e7K_66, e7K_258, e7K_93]
theorem e7ok_141 : CheckData e7C_141 e7K_141 e7P_141 e7G_141 e7Ct_141 e7Kt_141 e7Q_141 e7H_141 := by
  decide +kernel
theorem e7ca_141 : e7cert.CheckAt ⟨141, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_141
def e7Ct_142 : Fin 9 → Mat 9 := ![e7C_158, e7C_89, e7C_182, e7C_158, e7C_69, e7C_256, e7C_252, e7C_66, e7C_87]
def e7Kt_142 : Fin 9 → Fin 9 → ℕ := ![e7K_158, e7K_89, e7K_182, e7K_158, e7K_69, e7K_256, e7K_252, e7K_66, e7K_87]
theorem e7ok_142 : CheckData e7C_142 e7K_142 e7P_142 e7G_142 e7Ct_142 e7Kt_142 e7Q_142 e7H_142 := by
  decide +kernel
theorem e7ca_142 : e7cert.CheckAt ⟨142, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_142
def e7Ct_143 : Fin 9 → Mat 9 := ![e7C_259, e7C_113, e7C_194, e7C_174, e7C_255, e7C_145, e7C_67, e7C_260, e7C_95]
def e7Kt_143 : Fin 9 → Fin 9 → ℕ := ![e7K_259, e7K_113, e7K_194, e7K_174, e7K_255, e7K_145, e7K_67, e7K_260, e7K_95]
theorem e7ok_143 : CheckData e7C_143 e7K_143 e7P_143 e7G_143 e7Ct_143 e7Kt_143 e7Q_143 e7H_143 := by
  decide +kernel
theorem e7ca_143 : e7cert.CheckAt ⟨143, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_143
def e7Ct_144 : Fin 9 → Mat 9 := ![e7C_167, e7C_88, e7C_176, e7C_171, e7C_256, e7C_69, e7C_261, e7C_67, e7C_83]
def e7Kt_144 : Fin 9 → Fin 9 → ℕ := ![e7K_167, e7K_88, e7K_176, e7K_171, e7K_256, e7K_69, e7K_261, e7K_67, e7K_83]
theorem e7ok_144 : CheckData e7C_144 e7K_144 e7P_144 e7G_144 e7Ct_144 e7Kt_144 e7Q_144 e7H_144 := by
  decide +kernel
theorem e7ca_144 : e7cert.CheckAt ⟨144, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_144
def e7Ct_145 : Fin 9 → Mat 9 := ![e7C_175, e7C_109, e7C_195, e7C_175, e7C_257, e7C_68, e7C_143, e7C_262, e7C_96]
def e7Kt_145 : Fin 9 → Fin 9 → ℕ := ![e7K_175, e7K_109, e7K_195, e7K_175, e7K_257, e7K_68, e7K_143, e7K_262, e7K_96]
theorem e7ok_145 : CheckData e7C_145 e7K_145 e7P_145 e7G_145 e7Ct_145 e7Kt_145 e7Q_145 e7H_145 := by
  decide +kernel
theorem e7ca_145 : e7cert.CheckAt ⟨145, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_145
def e7Ct_146 : Fin 9 → Mat 9 := ![e7C_83, e7C_94, e7C_191, e7C_83, e7C_258, e7C_263, e7C_137, e7C_68, e7C_97]
def e7Kt_146 : Fin 9 → Fin 9 → ℕ := ![e7K_83, e7K_94, e7K_191, e7K_83, e7K_258, e7K_263, e7K_137, e7K_68, e7K_97]
theorem e7ok_146 : CheckData e7C_146 e7K_146 e7P_146 e7G_146 e7Ct_146 e7Kt_146 e7Q_146 e7H_146 := by
  decide +kernel
theorem e7ca_146 : e7cert.CheckAt ⟨146, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_146
def e7Ct_147 : Fin 9 → Mat 9 := ![e7C_70, e7C_218, e7C_74, e7C_116, e7C_98, e7C_264, e7C_265, e7C_266, e7C_118]
def e7Kt_147 : Fin 9 → Fin 9 → ℕ := ![e7K_70, e7K_218, e7K_74, e7K_116, e7K_98, e7K_264, e7K_265, e7K_266, e7K_118]
theorem e7ok_147 : CheckData e7C_147 e7K_147 e7P_147 e7G_147 e7Ct_147 e7Kt_147 e7Q_147 e7H_147 := by
  decide +kernel
theorem e7ca_147 : e7cert.CheckAt ⟨147, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_147
def e7Ct_148 : Fin 9 → Mat 9 := ![e7C_267, e7C_219, e7C_75, e7C_112, e7C_71, e7C_70, e7C_268, e7C_269, e7C_270]
def e7Kt_148 : Fin 9 → Fin 9 → ℕ := ![e7K_267, e7K_219, e7K_75, e7K_112, e7K_71, e7K_70, e7K_268, e7K_269, e7K_270]
theorem e7ok_148 : CheckData e7C_148 e7K_148 e7P_148 e7G_148 e7Ct_148 e7Kt_148 e7Q_148 e7H_148 := by
  decide +kernel
theorem e7ca_148 : e7cert.CheckAt ⟨148, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_148
def e7Ct_149 : Fin 9 → Mat 9 := ![e7C_265, e7C_210, e7C_76, e7C_110, e7C_72, e7C_271, e7C_70, e7C_272, e7C_209]
def e7Kt_149 : Fin 9 → Fin 9 → ℕ := ![e7K_265, e7K_210, e7K_76, e7K_110, e7K_72, e7K_271, e7K_70, e7K_272, e7K_209]
theorem e7ok_149 : CheckData e7C_149 e7K_149 e7P_149 e7G_149 e7Ct_149 e7Kt_149 e7Q_149 e7H_149 := by
  decide +kernel
theorem e7ca_149 : e7cert.CheckAt ⟨149, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_149

theorem e7chunk5 : ∀ (i : ℕ) (h : i < 506), 125 ≤ i → i < 150 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_125, e7ca_126, e7ca_127, e7ca_128, e7ca_129, e7ca_130, e7ca_131, e7ca_132, e7ca_133, e7ca_134, e7ca_135, e7ca_136, e7ca_137, e7ca_138, e7ca_139, e7ca_140, e7ca_141, e7ca_142, e7ca_143, e7ca_144, e7ca_145, e7ca_146, e7ca_147, e7ca_148, e7ca_149]

end QuiverMutation.COQ3
