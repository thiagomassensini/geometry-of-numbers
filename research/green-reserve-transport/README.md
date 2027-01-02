# Transporte das reservas na diagonal

Continuação do [#364](../green-connected-reserves/README.md). Usamos τ(n,s)
e R(n,s)=τ(n,s)τ(n,s+2)/τ(n,s+1)², com τ(0,s)=R(0,s)=1.
Todos os quocientes abaixo requerem denominadores não nulos.

## Três condensações

Para n≥1 ponha x=R(n,s), y=R(n,s+1), z=R(n,s+2), p=R(n−1,s+2).
Aplicar a condensação nos deslocamentos s,s+1,s+2 dá

$$
K=\frac{(x-1)(z-1)}{(y-1)^2},\qquad
R(n+1,s)=\frac{y^2}{p}K.
$$

Em [Transport.lean](Transport.lean), flow usa a,…,e para os cinco
determinantes da linha n, u,v,w para os três da linha n−1 começando em
s+2 e l,m,r para a saída. As hipóteses são três identidades de
condensação e não anulação de b,c,d,u,v,w,m. A identificação matricial
é a do #364. Nenhuma hipótese de positividade entra na igualdade.

A dinâmica requer duas linhas. Como a linha zero é constante, basta
fornecer a primeira linha inteira. Nela R(1,s)=hₛ hₛ₊₂/hₛ₊₁². Multiplicar
hⱼ por c·qʲ, c e q positivos, preserva a leitura. Isso perde a escala
absoluta e a razão geométrica, que precisam ser guardadas para recuperar h.

## Critério anterior à próxima linha

Fixe d=n+s+1. V(n)=R(n,d−n)/R(n−1,d−n+1)=y/p ao longo dessa diagonal.
Logo V(n+1)=V(n)K e V(1)=R(1,d−1). Para p,y positivos, a nova reserva
é maior que y exatamente quando yK>p. Isso é mais forte que ser maior
que um se y>1. Se V>1, a perda local 1−K pode consumir até 1−1/V
antes de anular o crescimento diagonal. Para α<1, a condição suficiente

$$
1-K\le \alpha(1-p/y)
\quad\Longrightarrow\quad
V_{novo}-1\ge(1-\alpha)(V-1)
$$

usa apenas os dados disponíveis. Em particular, a versão sem divisões
para y>1 é

$$
y[(y-1)^2-(x-1)(z-1)]\le\alpha(y-p)(y-1)^2.
$$

O produto cruzado fica intacto. A iteração fornece V(n)−1 ≥
(1−α)^(n−1)(V(1)−1) se a condição valer em cada passo. Os teoremas
trajectory e survival reindexam a velocidade inicial em zero. Cada
diagonal material é finita e a aplicação usa apenas os passos disponíveis.
A estimativa pode tender a zero. Não dá margem uniforme em profundidade.
Para passar a todas as ordens seria preciso controlar a primeira linha
inteira e as perdas em todas as diagonais, além dos sinais iniciais de h
para reconstruir τ por condensação. Não deduzimos essas premissas da theta.

## Experimento sem aumentar a ordem

[transport.py](transport.py) recompõe os 33 coeficientes de A com os
mesmos três canais I,E,T, Arb 2600 bits, grau 64 e resto profundo de
ordem 600 do #364. A soma precede a divisão de séries. Somente os 30
valores da primeira linha e a linha zero alimentam a evolução. Os excessos
do arquivo anterior servem exclusivamente para conferir sobreposição.
A fonte e a estimativa do resto são compartilhadas. Não há identificação
dos três canais com as parcelas Bézout nativas.

Em cada corte 128, 512, 1200 foram reproduzidas 240 reservas, das quais
210 calculadas pela dinâmica. Houve 40 passos com K<1. Todos passaram
no teste acima com α=0,91, escolhido após observar os dados. A maior
fração assinada (1−K)/(1−p/y) ficou em 0,900568048726116 em (5,12).
O menor ganho (R(n+1,s)−1)/(y−1) foi 1,0751502163125 em (10,8).
Neste último passo K≈0,94586. Exigir log-convexidade do excesso em s
descartaria esse caso. As três repartições repetem os mesmos testes.

Na mistura racional do #364 a primeira linha é positiva acima de um
nos quatro pontos fornecidos, mas a própria evolução dá R(2,1)≈0,857343.
A obstrução já está no padrão da primeira linha. Uma dinâmica fechada
não equivale à invariância de sua região positiva.

## Relação com os cumulantes

Na formulação histórica B*A=A log, a multiplicação por log n é derivação
para a convolução de Dirichlet por log(ab)=log a+log b. Com semente
unitária e séries formais locais, B é a derivada ponderada de log A.
Para a geradora par usamos a derivação ordinária A′/A com A(0)≠0.
A estrutura algébrica comum explica a síntese antes da divisão. Sozinha
não impõe a desigualdade de perda. Não identificamos esses cumulantes
com os de um perfil Green individual.

Execute `bash check.sh /caminho/para/CSA` com Mathlib e python-flint
0.8.0. O script audita os sete resultados Lean e reproduz
[transport.csv](transport.csv) e [result.txt](result.txt). Lean verifica
a álgebra e a indução condicional. Os testes da fonte são intervalares.
