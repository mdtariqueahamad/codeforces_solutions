#include <iostream>
using namespace std;

int solve(string &s) {

    string str;
    str += s[0];

    for(int i = 1; i < s.length(); i++) {

        int n = str.size()-1;
        if(str[n] == 'B' && s[i] == 'B') str += s[i];
        else if(str[n] == 'R') str[n] = 'B';
        else str += s[i];
    }

    if(str.back() == 'R') return str.length() - 1;

    return str.length();
}

int main() {

    int t;
    cin >> t;

    while(t--) {
        int n;
        cin >> n;
        string s;
        cin >> s;

        cout << solve(s) << endl;
    }

    return 0;
}