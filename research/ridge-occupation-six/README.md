# Margem de ocupação C2 até H₆ e K₆

Este módulo de pesquisa liga [GoN #331](https://github.com/thiagomassensini/geometry-of-numbers/pull/331) aos [CSA #130](https://github.com/thiagomassensini/carry-self-adjoint-operator/pull/130), [#131](https://github.com/thiagomassensini/carry-self-adjoint-operator/pull/131) e [#132](https://github.com/thiagomassensini/carry-self-adjoint-operator/pull/132). A ponte de energia usa o [CSA #118](https://github.com/thiagomassensini/carry-self-adjoint-operator/pull/118). O sentido de dependência é GoN research → CSA. Não foram modificados os módulos de fundação, os agregadores de produção ou os pins.

## Objetos

Fixe a dimensão d de uma torre de Hankel. A entrada complexa x tem dimensão 2d, com a norma do domínio original do CSA. O índice radial k e o corte N das células C2 são variáveis distintas. A profundidade material de Green também é distinta de ambos.

- E é a energia de fronteira completada.
- P é o pareamento completo de C2 na malha radial.
- Q_M é a leitura de centro e pernas no corte M.
- T_N é a ocupação múltipla assinada, isto é, a parte imaginária do produto interno das duas caudas vetoriais no corte N.
- L_N é a cota de ocupação do #132. A síntese dos termos simples inclui as duas interações cruzadas, antes de subtrair o módulo de T_N.

A identidade exata L_N = P − 2 max(T_N,0) fixa o sinal relevante. A parcela negativa de T_N não reduz L_N em relação a P.

## Estimativa sem hipótese de sinal

Em [RidgeOccupationSix.lean](RidgeOccupationSix.lean), `transfer_lower` permite partir de M e avaliar N em qualquer ordem. Vale

    L_N ≥ Q_M − Erro_M/2 − 2 max(T_N,0).

A prova usa as duas comparações de #131 e #132 no corte M e a identidade exata no corte N. Assim `occupation_lower_any_cutoff` garante para cada d e ε>0, eventualmente em k e simultaneamente para todo x e N,

    L_N ≥ E(x)/8 − ε ‖x‖² − 2 max(T_N,0).

O corte M utilizado na prova é o corte da cauda exata de #117. Para o corte de destino, `positive_charge_le_sensitivity` limita o custo por `nativeSourceC2TailErrorSensitivityBound d k N` vezes ‖x‖² quando os nós estão na faixa. Esse coeficiente tende a zero para k fixo admissível. Aplicando a estimativa anterior com ε/2 e reservando ε/2 para o custo, `occupation_lower_all_late` dá

    ∀ᶠ k, ∀ᶠ N, ∀ x,   L_N ≥ E(x)/8 − ε ‖x‖².

A estimativa vale em toda dimensão fixa, sem concluir o sinal de E. O limiar N₀ pode depender de k. A prova não estabelece um corte fixo para todas as malhas.

## Margem finita e testes restantes

`canonical_moments_eq_native` identifica a sequência canônica do GoN com a do CSA. `regression_H6_K6` certifica os dois blocos de tamanho seis. O #331 usa as restrições principais e o split exato de paridade para obter energia estritamente positiva em dimensão 2d, d=1,…,6. Não se usa positividade pontual de um perfil nem a dimensão de uma matriz Cauchy–Pick como substituta da dimensão de uma torre.

- `crossed_margin_le_six` e `occupation_margin_le_six` transportam a margem pelo corte original. Se a margem de referência for δ, qualquer corte com T_N ≤ δ ‖x‖²/4 preserva pelo menos a metade.
- `six_shared_margin` usa o mínimo a das seis constantes positivas de coercividade de E e ε=a/16. A margem δ=a/16 é comum às seis dimensões. Os filtros são combinados sobre Fin 6. Assim há um k₀ e, para cada k≥k₀, um N₀(k) comum às seis dimensões e a todos os vetores. Para N≥N₀(k), L_N ≥ δ ‖x‖². Não se fornece valor numérico de δ, k₀ ou N₀.
- `ridge_from_seven_iff` e `occupation_from_seven_iff` reduzem os dois testes globais ao caso n≥6, onde n é o tamanho anterior e a extensão tem dimensão n+1. O primeiro caso restante é 7×7. A equivalência usa a não recorrência do CSA #120 por meio do #130. A positividade em todas as ordens permanece aberta.

## Verificação dirigida

Usar Lean 4.32.0, o GoN na base 54c37f5 e o CSA em bda0ae289015eb5f93d02a64120410bfd0430093 com os módulos de #132 já compilados. O objeto Git de #118 em 9f3e0438182379f8a3fc12b369154f1c1335f9a2 precisa existir no clone CSA. São necessários os caches anteriores de pesquisa do GoN nas pastas enumeradas em [check.sh](check.sh), como no compilador de #331. A verificação não instala dependências.

    bash research/ridge-occupation-six/check.sh CAMINHO_CSA CACHE_GON RAIZ_OLEAN_CSA

O segundo argumento assume por padrão o checkout GoN. O terceiro assume .lake/build/lib/lean do CSA e deve conter a pasta CarrySelfAdjointOperator. O script cria uma árvore temporária, recompila a ponte do #118 diretamente do objeto Git e os módulos CanonicalClockGap, Regression e CanonicalBoundaryTransfer dos fontes locais. Depois verifica os novos arquivos com avisos como erros e executa o verificador de axiomas do CSA. A validação é dirigida, com dependências pré-compiladas. O workflow principal do GoN não cobre automaticamente este módulo de pesquisa.
