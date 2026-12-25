#include <iostream>
using namespace std;

int solve(string &s) {

    int count = 0, ans = 0;

    for(char c: s) {
        if('.' == c) {
            count++;
            ans++;
        } else count = 0;

        if(count >= 3) return 2;
    }

    return ans;
}
int main() {

    int n;
    cin >> n;

    for(int i = 0; i < n; i++) {
        int sz;
        cin >> sz;
        string s;
        cin >> s;

        cout << solve(s) << endl;
        
    }

    return 0;
}